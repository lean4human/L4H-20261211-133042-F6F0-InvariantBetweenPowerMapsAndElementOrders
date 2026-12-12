import Mathlib.NumberTheory.Divisors
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite

namespace PowerMapCounts

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]

abbrev Roots (A : Type) [Group A] (n : ℕ) := {x : A // x ^ n = 1}
abbrev Orders (A : Type) [Group A] (n : ℕ) := {x : A // orderOf x = n}

noncomputable def orderCount (A : Type) [Group A] (n : ℕ) : ℕ := Nat.card (Orders A n)

noncomputable def squareCount (A : Type) [Group A] : ℕ :=
  Nat.card (Set.range (fun x : A => x ^ (2 : ℕ)))

omit [Finite G] in
theorem roots_le_of_conjugacy (n : ℕ) (f : G ≃ H)
    (commutes : ∀ g : G, f (g ^ n) = (f g) ^ n) :
    Nat.card (Roots G n) ≤ Nat.card (Roots H n) := by
  let a := f (1 : G)
  have fixed : a ^ n = a := by simpa [a] using (commutes 1).symm
  let mapRoot (x : Roots G n) : Roots H n :=
    ⟨f x.val * a⁻¹, by
      have hx : (f x.val) ^ n = a := by rw [← commutes, x.property]
      have c : Commute (f x.val) a := by rw [← hx]; exact Commute.self_pow _ _
      rw [c.inv_right.mul_pow, inv_pow, hx, fixed, mul_inv_cancel]⟩
  apply Nat.card_le_card_of_injective mapRoot
  intro x y same
  exact Subtype.ext (f.injective (mul_right_cancel (congrArg Subtype.val same)))

theorem roots_eq_of_conjugacy (n : ℕ) (f : G ≃ H)
    (commutes : ∀ g : G, f (g ^ n) = (f g) ^ n) :
    Nat.card (Roots G n) = Nat.card (Roots H n) := by
  apply Nat.le_antisymm (roots_le_of_conjugacy n f commutes)
  apply roots_le_of_conjugacy n f.symm
  intro h
  apply f.injective
  simp [commutes]

noncomputable def rootOrderEquiv (A : Type) [Group A] {n : ℕ} (hn : 0 < n) :
    Roots A n ≃ Σ d : n.divisors, Orders A d.val where
  toFun x := ⟨⟨orderOf x.val, Nat.mem_divisors.mpr
    ⟨orderOf_dvd_iff_pow_eq_one.mpr x.property, Nat.ne_of_gt hn⟩⟩, ⟨x.val, rfl⟩⟩
  invFun x := ⟨x.2.val, orderOf_dvd_iff_pow_eq_one.mp (by
    rw [x.2.property]
    exact (Nat.mem_divisors.mp x.1.property).1)⟩
  left_inv x := by rfl
  right_inv x := by
    rcases x with ⟨⟨d, hd⟩, x, hx⟩
    change orderOf x = d at hx
    subst d
    rfl

theorem roots_eq_sum (A : Type) [Group A] [Finite A] {n : ℕ} (hn : 0 < n) :
    Nat.card (Roots A n) = ∑ d ∈ n.divisors, orderCount A d := by
  classical
  rw [Nat.card_congr (rootOrderEquiv A hn), Nat.card_sigma]
  exact Finset.sum_attach n.divisors (orderCount A)

theorem orderCounts_of_rootCounts (h : ∀ n : ℕ, Nat.card (Roots G n) = Nat.card (Roots H n)) :
    ∀ n : ℕ, orderCount G n = orderCount H n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases z : n = 0
      · subst n
        have : IsEmpty (Orders G 0) := ⟨fun x => (Nat.ne_of_gt (orderOf_pos x.val)) x.property⟩
        have : IsEmpty (Orders H 0) := ⟨fun x => (Nat.ne_of_gt (orderOf_pos x.val)) x.property⟩
        simp [orderCount]
      · have hn := Nat.pos_of_ne_zero z
        have member : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, z⟩
        have hr := h n
        rw [roots_eq_sum G hn, roots_eq_sum H hn,
          ← Finset.sum_erase_add _ _ member, ← Finset.sum_erase_add _ _ member] at hr
        have rest : (∑ d ∈ n.divisors.erase n, orderCount G d) =
            ∑ d ∈ n.divisors.erase n, orderCount H d := by
          apply Finset.sum_congr rfl
          intro d hd
          obtain ⟨ne, hd⟩ := Finset.mem_erase.mp hd
          exact ih d (lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1) ne)
        omega

theorem orderCounts_of_powers
    (h : ∀ t : ℤ, ∃ f : G ≃ H, ∀ x : G, f (x ^ t) = (f x) ^ t) :
    ∀ n : ℕ, orderCount G n = orderCount H n := by
  apply orderCounts_of_rootCounts
  intro n
  obtain ⟨f, hf⟩ := h (n : ℤ)
  exact roots_eq_of_conjugacy n f (by simpa only [zpow_natCast] using hf)

noncomputable def squareEquiv (f : G ≃ H)
    (h : ∀ x : G, f (x ^ (2 : ℕ)) = (f x) ^ (2 : ℕ)) :
    Set.range (fun x : G => x ^ (2 : ℕ)) ≃ Set.range (fun x : H => x ^ (2 : ℕ)) := by
  apply f.subtypeEquiv
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨f y, (h y).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨f.symm y, f.injective ?_⟩
    rw [h, f.apply_symm_apply]
    exact hy

omit [Finite G] [Finite H] in
theorem squareCount_of_powers
    (h : ∀ t : ℤ, ∃ f : G ≃ H, ∀ x : G, f (x ^ t) = (f x) ^ t) :
    squareCount G = squareCount H := by
  obtain ⟨f, hf⟩ := h (2 : ℤ)
  change ∀ x, f (x ^ ((2 : ℕ) : ℤ)) = f x ^ ((2 : ℕ) : ℤ) at hf
  exact Nat.card_congr (squareEquiv f (by simpa only [zpow_natCast] using hf))

theorem squareCount_prod (A B : Type) [Group A] [Group B] :
    squareCount (A × B) = squareCount A * squareCount B := by
  unfold squareCount
  change Nat.card (Set.range (Prod.map (fun x : A => x ^ (2 : ℕ)) (fun x : B => x ^ (2 : ℕ)))) = _
  rw [Set.range_prodMap]
  exact (Nat.card_congr (Equiv.Set.prod _ _)).trans (Nat.card_prod _ _)

def rootsProdEquiv (A B : Type) [Group A] [Group B] (n : ℕ) :
    Roots (A × B) n ≃ Roots A n × Roots B n where
  toFun x := (⟨x.val.1, congrArg Prod.fst x.property⟩,
    ⟨x.val.2, congrArg Prod.snd x.property⟩)
  invFun p := ⟨(p.1.val, p.2.val), Prod.ext p.1.property p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rootCount_prod (A B : Type) [Group A] [Group B] (n : ℕ) :
    Nat.card (Roots (A × B) n) = Nat.card (Roots A n) * Nat.card (Roots B n) :=
  (Nat.card_congr (rootsProdEquiv A B n)).trans (Nat.card_prod _ _)

end PowerMapCounts
