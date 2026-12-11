import Mathlib

structure PowerMapFiniteGroup where
  carrier : Type
  group : Group carrier
  finite : Finite carrier

def wishpool_target_prop : Prop :=
  let powerMapEquiv : PowerMapFiniteGroup → PowerMapFiniteGroup → Prop :=
    fun G H =>
      letI : Group G.carrier := G.group
      letI : Group H.carrier := H.group
      ∀ t : ℤ, ∃ f : G.carrier ≃ H.carrier,
        ∀ g : G.carrier, f (g ^ t) = (f g) ^ t
  let orderMultisetEquiv : PowerMapFiniteGroup → PowerMapFiniteGroup → Prop :=
    fun G H =>
      letI : Group G.carrier := G.group
      letI : Group H.carrier := H.group
      ∀ n : ℕ,
        Nat.card {g : G.carrier // orderOf g = n} =
          Nat.card {h : H.carrier // orderOf h = n}
  let strictRefines :
      (PowerMapFiniteGroup → PowerMapFiniteGroup → Prop) →
      (PowerMapFiniteGroup → PowerMapFiniteGroup → Prop) → Prop :=
    fun r s =>
      (∀ G H, r G H → s G H) ∧ ∃ G H, s G H ∧ ¬ r G H
  ∃ R : PowerMapFiniteGroup → PowerMapFiniteGroup → Prop,
    Equivalence R ∧ strictRefines powerMapEquiv R ∧ strictRefines R orderMultisetEquiv
