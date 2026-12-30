import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

theorem isDer_map_zero {Ω : Type} [Field Ω] {C L : Subfield Ω} {D : Ω → Ω} (hD : IsDer C L D) : D 0 = 0 := by
  have h := (hD.1 0 (zero_mem L) 0 (zero_mem L)).1
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem isDer_map_sum {Ω : Type} [Field Ω] {C L : Subfield Ω} {D : Ω → Ω} (hD : IsDer C L D) {ι : Type}
    (s : Finset ι) (a : ι → Ω) (ha : ∀ i ∈ s, a i ∈ L) : D (∑ i ∈ s, a i) = ∑ i ∈ s, D (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDer_map_zero hD
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h1 : a i ∈ L := ha i (Finset.mem_insert_self i s)
    have h2 : ∑ j ∈ s, a j ∈ L := sum_mem fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [(hD.1 _ h1 _ h2).1, ih fun j hj => ha j (Finset.mem_insert_of_mem hj)]

section
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (R : Type) [Field R] [Algebra (RatFunc k) R]
  [FiniteDimensional (RatFunc k) R] [Algebra k R] [IsScalarTower k (RatFunc k) R]
  {Ω : Type} [Field Ω] [Algebra k Ω]

theorem derivative_hyperplane_equation_eq_zero (hch : ChainStatement k R) {n : ℕ} (f : Fin n → R) (θ : Fin n → Ω) (φ : R →ₐ[k] Ω)
    (hφ : ∑ j, θ j * φ (f j) = 0) {C L : Subfield Ω} {D : Ω → Ω} (hD : IsDer C L D)
    (hC : ∀ c : k, φ (algebraMap k R c) ∈ C) (hL : ∀ a, φ a ∈ L) (hθ : ∀ l, θ l ∈ L) (k0 : Fin n)
    (hθD : ∀ l, D (θ l) = if k0 = l then θ l else 0) :
    θ k0 * φ (f k0) + (∑ l, θ l * φ (dx k R (f l))) * D (φ (algebraMap (RatFunc k) R RatFunc.X)) = 0 := by
  have hc := hch Ω (φ : R →+* Ω) C L D hD hC hL
  have h1 := congrArg D hφ
  rw [isDer_map_zero hD, isDer_map_sum hD _ _ fun l _ => mul_mem (hθ l) (hL _)] at h1
  have h2 : ∀ l, D (θ l * φ (f l)) = θ l * (φ (dx k R (f l)) * D (φ (algebraMap (RatFunc k) R RatFunc.X))) +
      φ (f l) * (if k0 = l then θ l else 0) := fun l => by
    rw [(hD.1 _ (hθ l) _ (hL _)).2, ← hθD l]
    congr 1
    exact congrArg (θ l * ·) (hc (f l))
  simp only [h2, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
  rw [← h1, Finset.sum_mul]
  simp only [mul_assoc]
  ring
end
end
end AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
