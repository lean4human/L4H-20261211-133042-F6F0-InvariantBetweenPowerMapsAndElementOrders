import PowerMapCounts
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace PowerMapWitnesses

open PowerMapCounts

abbrev A := Multiplicative (ZMod 4 × ZMod 4)
abbrev B := QuaternionGroup 2 × Multiplicative (ZMod 2)
abbrev C := Multiplicative (ZMod 3)

theorem rootCount_filter (X : Type) [Group X] [Fintype X] [DecidableEq X] (n : ℕ) :
    Nat.card (Roots X n) = (Finset.univ.filter (fun x : X => x ^ n = 1)).card :=
  Nat.subtype_card _ (fun x => by simp)

theorem squareCount_image (X : Type) [Group X] [Fintype X] [DecidableEq X] :
    squareCount X = (Finset.univ.image (fun x : X => x ^ (2 : ℕ))).card := by
  unfold squareCount
  have h : (↑(Finset.univ.image (fun x : X => x ^ (2 : ℕ))) : Set X) =
      Set.range (fun x : X => x ^ (2 : ℕ)) := by
    ext x
    simp [Set.mem_range]
  rw [← h]
  exact Nat.card_eq_finsetCard _

theorem A_pow_four : ∀ x : A, x ^ (4 : ℕ) = 1 := by decide

theorem B_pow_four : ∀ x : B, x ^ (4 : ℕ) = 1 := by decide

theorem pow_mod_four {X : Type} [Group X] (x : X) (h : x ^ (4 : ℕ) = 1) (n : ℕ) :
    x ^ (n % 4) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, h, one_pow, mul_one]

theorem rootCount_mod_four (X : Type) [Group X] (h : ∀ x : X, x ^ (4 : ℕ) = 1) (n : ℕ) :
    Nat.card (Roots X n) = Nat.card (Roots X (n % 4)) := by
  have eq : Roots X (n % 4) = Roots X n := by
    simp only [Roots]
    congr 1
    funext x
    rw [pow_mod_four x (h x)]
  rw [eq]

theorem rootCount_small (k : Fin 4) :
    (Finset.univ.filter (fun x : A => x ^ k.val = 1)).card =
      (Finset.univ.filter (fun x : B => x ^ k.val = 1)).card := by
  revert k
  decide

theorem base_rootCounts (n : ℕ) : Nat.card (Roots A n) = Nat.card (Roots B n) := by
  rw [rootCount_mod_four A A_pow_four n, rootCount_mod_four B B_pow_four n,
    rootCount_filter, rootCount_filter]
  exact rootCount_small ⟨n % 4, Nat.mod_lt _ (by decide)⟩

theorem base_orderCounts : ∀ n : ℕ, orderCount A n = orderCount B n :=
  orderCounts_of_rootCounts base_rootCounts

theorem product_orderCounts : ∀ n : ℕ, orderCount (A × C) n = orderCount (B × C) n := by
  apply orderCounts_of_rootCounts
  intro n
  rw [rootCount_prod, rootCount_prod, base_rootCounts]

theorem A_squares : squareCount A = 4 := by rw [squareCount_image]; decide

theorem B_squares : squareCount B = 2 := by rw [squareCount_image]; decide

theorem C_squares : squareCount C = 3 := by rw [squareCount_image]; decide

end PowerMapWitnesses
