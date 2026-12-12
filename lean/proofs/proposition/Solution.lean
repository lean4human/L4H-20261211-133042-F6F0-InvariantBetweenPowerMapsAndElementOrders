import Target
import PowerMapWitnesses

theorem wishpool_solution : wishpool_target_prop := by
  let powerSame (G H : PowerMapFiniteGroup) : Prop :=
    letI : Group G.carrier := G.group
    letI : Group H.carrier := H.group
    ∀ t : ℤ, ∃ f : G.carrier ≃ H.carrier, ∀ g : G.carrier, f (g ^ t) = (f g) ^ t
  let frequency (G : PowerMapFiniteGroup) := @PowerMapCounts.orderCount G.carrier G.group
  let squares (G : PowerMapFiniteGroup) := @PowerMapCounts.squareCount G.carrier G.group
  let R (G H : PowerMapFiniteGroup) : Prop :=
    (∀ n : ℕ, frequency G n = frequency H n) ∧ squares G % 3 = squares H % 3
  have equalSquares (G H : PowerMapFiniteGroup) (h : powerSame G H) : squares G = squares H :=
    @PowerMapCounts.squareCount_of_powers G.carrier H.carrier G.group H.group h
  let GA : PowerMapFiniteGroup := ⟨PowerMapWitnesses.A, inferInstance, inferInstance⟩
  let GB : PowerMapFiniteGroup := ⟨PowerMapWitnesses.B, inferInstance, inferInstance⟩
  let GAC : PowerMapFiniteGroup := ⟨PowerMapWitnesses.A × PowerMapWitnesses.C, inferInstance, inferInstance⟩
  let GBC : PowerMapFiniteGroup := ⟨PowerMapWitnesses.B × PowerMapWitnesses.C, inferInstance, inferInstance⟩
  have aSquares : squares GA = 4 := PowerMapWitnesses.A_squares
  have bSquares : squares GB = 2 := PowerMapWitnesses.B_squares
  have acSquares : squares GAC = 12 := by
    change PowerMapCounts.squareCount (PowerMapWitnesses.A × PowerMapWitnesses.C) = 12
    rw [PowerMapCounts.squareCount_prod, PowerMapWitnesses.A_squares, PowerMapWitnesses.C_squares]
  have bcSquares : squares GBC = 6 := by
    change PowerMapCounts.squareCount (PowerMapWitnesses.B × PowerMapWitnesses.C) = 6
    rw [PowerMapCounts.squareCount_prod, PowerMapWitnesses.B_squares, PowerMapWitnesses.C_squares]
  refine ⟨R, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · constructor
    · intro G
      exact ⟨fun _ => rfl, rfl⟩
    · intro G H h
      exact ⟨fun n => (h.1 n).symm, h.2.symm⟩
    · intro G H K gh hk
      exact ⟨fun n => (gh.1 n).trans (hk.1 n), gh.2.trans hk.2⟩
  · intro G H h
    exact ⟨@PowerMapCounts.orderCounts_of_powers G.carrier H.carrier G.group H.group G.finite H.finite h,
      congrArg (fun n : ℕ => n % 3) (equalSquares G H h)⟩
  · refine ⟨GAC, GBC, ⟨PowerMapWitnesses.product_orderCounts, ?_⟩, ?_⟩
    · rw [acSquares, bcSquares]
    · intro h
      have eq := equalSquares GAC GBC h
      rw [acSquares, bcSquares] at eq
      omega
  · intro G H h
    exact h.1
  · refine ⟨GA, GB, PowerMapWitnesses.base_orderCounts, ?_⟩
    intro h
    have eq := h.2
    rw [aSquares, bSquares] at eq
    omega
