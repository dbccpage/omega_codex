import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def UnitDivisorProduct (u : C.CurvePlace₂ → Ωˣ) (D : C.Dv) : Ωˣ := D.prod fun V n => u V ^ n

theorem unitDivisorProduct_add (u : C.CurvePlace₂ → Ωˣ) (A B : C.Dv) :
    UnitDivisorProduct u (A + B) = UnitDivisorProduct u A * UnitDivisorProduct u B :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

theorem unitDivisorProduct_zero (u : C.CurvePlace₂ → Ωˣ) : UnitDivisorProduct u (0 : C.Dv) = 1 :=
  Finsupp.prod_zero_index

theorem unitDivisorProduct_neg (u : C.CurvePlace₂ → Ωˣ) (A : C.Dv) :
    UnitDivisorProduct u (-A) = (UnitDivisorProduct u A)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← unitDivisorProduct_add, neg_add_cancel, unitDivisorProduct_zero]

theorem unitDivisorProduct_mul (u w : C.CurvePlace₂ → Ωˣ) (A : C.Dv) :
    UnitDivisorProduct (fun V => u V * w V) A = UnitDivisorProduct u A * UnitDivisorProduct w A := by
  unfold UnitDivisorProduct
  simp only [mul_zpow]
  exact Finsupp.prod_mul

theorem unitDivisorProduct_sq (u r : C.CurvePlace₂ → Ωˣ) (hr : ∀ V, r V * r V = (u V)⁻¹) (A : C.Dv) :
    UnitDivisorProduct r A * UnitDivisorProduct r A * UnitDivisorProduct u A = 1 := by
  rw [← unitDivisorProduct_mul, ← unitDivisorProduct_mul]
  simp only [hr, inv_mul_cancel]
  unfold UnitDivisorProduct
  simp

def UnitProductHomDegreeZero (r : C.CurvePlace₂ → Ωˣ) : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ where
  toFun X := Additive.ofMul (UnitDivisorProduct r (X : C.Dv))
  map_zero' := by
    simp only [ZeroMemClass.coe_zero, unitDivisorProduct_zero]
    rfl
  map_add' X Y := by
    simp only [AddSubgroup.coe_add, unitDivisorProduct_add]
    rfl

theorem unitProductHomDegreeZero_apply (r : C.CurvePlace₂ → Ωˣ) (X : ↥(B.DegreeZeroDivisors Ω C.F)) :
    Additive.toMul (UnitProductHomDegreeZero r X) = UnitDivisorProduct r (X : C.Dv) := rfl

theorem mul_inv_unitDivisorProduct_mul_self_eq_one (u : C.CurvePlace₂ → Ωˣ) (a : Ωˣ) (d : C.Dv → Ω) (κ D₀ : C.Dv)
    (h1 : d (2 • κ - D₀) * (UnitDivisorProduct u D₀ : Ω) = a * d D₀)
    (h2 : d (2 • κ - (2 • κ - D₀)) * (UnitDivisorProduct u (2 • κ - D₀) : Ω) = a * d (2 • κ - D₀))
    (h0 : d D₀ = 1) :
    ((a * (UnitDivisorProduct u κ)⁻¹ : Ωˣ) : Ω) * ((a * (UnitDivisorProduct u κ)⁻¹ : Ωˣ) : Ω) = 1 := by
  have e3 : UnitDivisorProduct u (2 • κ - D₀) * UnitDivisorProduct u D₀ = UnitDivisorProduct u κ * UnitDivisorProduct u κ := by
    rw [← unitDivisorProduct_add, ← unitDivisorProduct_add, sub_add_cancel, two_nsmul]
  have e3' : (UnitDivisorProduct u (2 • κ - D₀) : Ω) * (UnitDivisorProduct u D₀ : Ω) =
      (UnitDivisorProduct u κ : Ω) * (UnitDivisorProduct u κ : Ω) := by
    rw [← Units.val_mul, e3, Units.val_mul]
  have e1 : (UnitDivisorProduct u κ : Ω) * ((UnitDivisorProduct u κ)⁻¹ : Ωˣ) = 1 := Units.mul_inv _
  rw [sub_sub_cancel, h0] at h2
  rw [h0, mul_one] at h1
  rw [Units.val_mul]
  set ik : Ω := (((UnitDivisorProduct u κ)⁻¹ : Ωˣ) : Ω)
  linear_combination ik ^ 2 * (-(a : Ω) * h1 - (UnitDivisorProduct u D₀ : Ω) * h2 + e3') +
    ((UnitDivisorProduct u κ : Ω) * ik + 1) * e1

theorem unitDivisorProduct_neg_mul_eq (u r : C.CurvePlace₂ → Ωˣ) (hr : ∀ V, r V * r V = (u V)⁻¹) (a : Ωˣ) (d : C.Dv → Ω)
    (κ X : C.Dv)
    (h : d (2 • κ - (κ + X)) * (UnitDivisorProduct u (κ + X) : Ω) = a * d (κ + X)) :
    (UnitDivisorProduct r (-X) : Ω) * d (κ - X) =
      ((a * (UnitDivisorProduct u κ)⁻¹ : Ωˣ) : Ω) * (UnitDivisorProduct r X : Ω) * d (κ + X) := by
  have hk : 2 • κ - (κ + X) = κ - X := by rw [two_nsmul]; abel
  rw [hk, unitDivisorProduct_add, Units.val_mul] at h
  have e2 := unitDivisorProduct_sq u r hr X
  have e2' : (UnitDivisorProduct u X : Ω) * ((UnitDivisorProduct r X : Ω)) ^ 2 - 1 = 0 := by
    have := congrArg (fun z : Ωˣ => (z : Ω)) e2
    simp only [Units.val_mul, Units.val_one] at this
    linear_combination this
  have e1 : (UnitDivisorProduct u κ : Ω) * ((UnitDivisorProduct u κ)⁻¹ : Ωˣ) - 1 = 0 := by
    rw [Units.mul_inv]; ring
  have e3 : (UnitDivisorProduct r X : Ω) * ((UnitDivisorProduct r X)⁻¹ : Ωˣ) - 1 = 0 := by
    rw [Units.mul_inv]; ring
  rw [unitDivisorProduct_neg, Units.val_mul]
  set ik : Ω := (((UnitDivisorProduct u κ)⁻¹ : Ωˣ) : Ω)
  set iρ : Ω := (((UnitDivisorProduct r X)⁻¹ : Ωˣ) : Ω)
  set ρ : Ω := ((UnitDivisorProduct r X : Ωˣ) : Ω)
  set pk : Ω := ((UnitDivisorProduct u κ : Ωˣ) : Ω)
  set pX : Ω := ((UnitDivisorProduct u X : Ωˣ) : Ω)
  linear_combination (-(iρ * d (κ - X) * pX * ρ ^ 2)) * e1 + (-(iρ * d (κ - X))) * e2' +
    (iρ * ρ ^ 2 * ik) * h + ((a : Ω) * ik * ρ * d (κ + X)) * e3

end PadicSections.G.ThetaVarieties
