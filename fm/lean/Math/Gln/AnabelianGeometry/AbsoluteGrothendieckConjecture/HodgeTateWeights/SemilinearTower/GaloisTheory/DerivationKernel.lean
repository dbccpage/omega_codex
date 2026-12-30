import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.Main

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open Polynomial
noncomputable section
variable {K C : Type} [Field K] [Field C]

def IsDerivationAlong₂ (f : K →+* C) (A : Subfield K) (δ : K → C) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, δ (a + b) = δ a + δ b) ∧ ∀ a ∈ A, ∀ b ∈ A, δ (a * b) = f a * δ b + f b * δ a

variable {f : K →+* C} {A : Subfield K} {δ : K → C}

theorem derivationAlong_map_zero (h : IsDerivationAlong₂ f A δ) : δ 0 = 0 := by
  have := h.1 0 A.zero_mem 0 A.zero_mem
  rw [add_zero] at this
  linear_combination -this

theorem derivationAlong_map_one (h : IsDerivationAlong₂ f A δ) : δ 1 = 0 := by
  have := h.2 1 A.one_mem 1 A.one_mem
  rw [mul_one, map_one] at this
  linear_combination -this

def derivationAlongKernel (h : IsDerivationAlong₂ f A δ) : Subfield K where
  carrier := {a | a ∈ A ∧ δ a = 0}
  mul_mem' := fun {a b} ha hb => ⟨A.mul_mem ha.1 hb.1, by rw [h.2 a ha.1 b hb.1, ha.2, hb.2]; ring⟩
  one_mem' := ⟨A.one_mem, derivationAlong_map_one h⟩
  add_mem' := fun {a b} ha hb => ⟨A.add_mem ha.1 hb.1, by rw [h.1 a ha.1 b hb.1, ha.2, hb.2]; ring⟩
  zero_mem' := ⟨A.zero_mem, derivationAlong_map_zero h⟩
  neg_mem' := fun {a} ha => ⟨A.neg_mem ha.1, by
    have := h.1 a ha.1 (-a) (A.neg_mem ha.1)
    rw [add_neg_cancel, derivationAlong_map_zero h, ha.2, zero_add] at this
    exact this.symm⟩
  inv_mem' := fun a ha => ⟨A.inv_mem ha.1, by
    by_cases h0 : a = 0
    · rw [h0, inv_zero]; exact derivationAlong_map_zero h
    · have := h.2 a ha.1 a⁻¹ (A.inv_mem ha.1)
      rw [mul_inv_cancel₀ h0, derivationAlong_map_one h, ha.2, mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left ((map_ne_zero f).mpr h0)⟩

theorem derivationAlong_aeval (h : IsDerivationAlong₂ f A δ) {R : Type} [Field R] [Algebra R K]
    (hR : ∀ r : R, algebraMap R K r ∈ derivationAlongKernel h) {s : K} (hs : s ∈ A) (q : R[X]) :
    aeval s q ∈ A ∧ δ (aeval s q) = f (aeval s (derivative q)) * δ s := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C, derivative_C, map_zero, map_zero, zero_mul]; exact hR a
  | add q r hq hr =>
    rw [map_add, map_add, map_add, map_add, h.1 _ hq.1 _ hr.1, hq.2, hr.2]
    exact ⟨A.add_mem hq.1 hr.1, by ring⟩
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C a * X ^ n = r at ih
    rw [derivative_mul, derivative_X, mul_one, map_mul, aeval_X, map_add, map_mul,
      aeval_X, h.2 _ ih.1 _ hs, ih.2, map_add, map_mul f]
    exact ⟨A.mul_mem ih.1 hs, by ring⟩

theorem derivationAlong_eq_zero_of_isIntegral₂ (h : IsDerivationAlong₂ f A δ) {R : Type} [Field R] [CharZero R] [Algebra R K]
    (hR : ∀ r : R, algebraMap R K r ∈ derivationAlongKernel h) {s : K} (hs : s ∈ A) (hi : IsIntegral R s) : δ s = 0 := by
  have h1 := (derivationAlong_aeval h hR hs (minpoly R s)).2
  rw [minpoly.aeval, derivationAlong_map_zero h] at h1
  have hsep : (minpoly R s).Separable := (minpoly.irreducible hi).separable
  have h2 : aeval s (derivative (minpoly R s)) ≠ 0 := hsep.aeval_derivative_ne_zero (minpoly.aeval R s)
  exact (mul_eq_zero.mp h1.symm).resolve_left ((map_ne_zero f).mpr h2)

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
