import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSymmetry.SignUnits

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {C : Cv K Ω}

theorem theta_cross_relation_canonical_dual (hC : C.IsCurveModelWithThetaCharacteristic) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (d : C.Dv → Ω)
    (hld : ∀ (V : C.CurvePlace₂) (t f f' : C.F) (m m' : ℤ), B.IsUnif V t →
      V.1.valuation f ≤ V.1.valuation t ^ (-m) → V.1.valuation f' ≤ V.1.valuation t ^ (-m') →
      C.cf V t (m + m') (f * f') = C.cf V t m f * C.cf V t m' f')
    (hR : ∀ Z : C.Dv, Z.deg = (C.g : ℤ) → ∃ h : C.F, IsLeadingCoeffRepresentative Φ d Z h)
    (u : C.CurvePlace₂ → Ωˣ) (hu : ∀ V V' : C.CurvePlace₂, V ≠ V' → ∀ f ∈ B.LSp (2 • C.κ + C.pnt V + C.pnt V'),
      (u V : Ω) * ResidueCoefficient Φ V f + (u V' : Ω) * ResidueCoefficient Φ V' f = 0)
    (Z : C.Dv) (hZ : Z.deg = (C.g : ℤ)) {V V' : C.CurvePlace₂} (hne : V ≠ V') :
    d (Z - C.pnt V) * (d (2 • C.κ - (Z - C.pnt V')) *
        (UnitPowerProduct (fun W => u W * CanonicalSignUnit Φ W) (Z - C.pnt V') : Ω)) =
      d (Z - C.pnt V') * (d (2 • C.κ - (Z - C.pnt V)) *
        (UnitPowerProduct (fun W => u W * CanonicalSignUnit Φ W) (Z - C.pnt V) : Ω)) := by
  set Z₂ := 2 • C.κ - Z + C.pnt V + C.pnt V' with hZ₂
  have hdeg2 : Z₂.deg = (C.g : ℤ) := by
    rw [hZ₂, deg_add_pnt hC, deg_add_pnt hC, curveDivisor_deg_sub, deg_two_smul_thetaCharacteristic hC, hZ]; ring
  obtain ⟨h, hh, hhR⟩ := hR Z hZ
  obtain ⟨h₂, hh₂, hh₂R⟩ := hR Z₂ hdeg2
  have hprod : h * h₂ ∈ B.LSp (2 • C.κ + C.pnt V + C.pnt V') := by
    have := mul_mem_riemannRochSpace_add₂ hh hh₂
    rwa [show Z + Z₂ = 2 • C.κ + C.pnt V + C.pnt V' by rw [hZ₂]; abel] at this
  have rel := hu V V' hne (h * h₂) hprod
  have hvZ : ∀ W, W.1.valuation h ≤ W.1.valuation (Φ.t W) ^ (-(Z W)) :=
    fun W => (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hh) W _ (Φ.ht W)
  have hvZ₂ : ∀ W, W.1.valuation h₂ ≤ W.1.valuation (Φ.t W) ^ (-(Z₂ W)) :=
    fun W => (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hh₂) W _ (Φ.ht W)
  have hiV : Z V + Z₂ V = (2 • C.κ) V + 1 := by
    rw [hZ₂, divisor_add_point_apply, divisor_add_point_apply, if_pos rfl, if_neg hne.symm, Finsupp.sub_apply]; ring
  have hiV' : Z V' + Z₂ V' = (2 • C.κ) V' + 1 := by
    rw [hZ₂, divisor_add_point_apply, divisor_add_point_apply, if_pos rfl, if_neg hne, Finsupp.sub_apply]; ring
  have hlV : ResidueCoefficient Φ V (h * h₂) =
      C.cf V (Φ.t V) (Z V) h * C.cf V (Φ.t V) (Z₂ V) h₂ := by
    unfold ResidueCoefficient; rw [← hiV]; exact hld V _ h h₂ _ _ (Φ.ht V) (hvZ V) (hvZ₂ V)
  have hlV' : ResidueCoefficient Φ V' (h * h₂) =
      C.cf V' (Φ.t V') (Z V') h * C.cf V' (Φ.t V') (Z₂ V') h₂ := by
    unfold ResidueCoefficient; rw [← hiV']; exact hld V' _ h h₂ _ _ (Φ.ht V') (hvZ V') (hvZ₂ V')
  rw [hlV, hlV'] at rel
  have e1 := hhR V
  have e2 := hhR V'
  have e3 := hh₂R V
  have e4 := hh₂R V'
  rw [show Z₂ - C.pnt V = 2 • C.κ - (Z - C.pnt V') by rw [hZ₂]; abel] at e3
  rw [show Z₂ - C.pnt V' = 2 • C.κ - (Z - C.pnt V) by rw [hZ₂]; abel] at e4
  rw [e1, e2, e3, e4]
  have hs := frameSign_mul_complement_eq_neg Φ (2 • C.κ) Z hne
  rw [← hZ₂] at hs
  have q1 := frameSign_mul_self Φ Z V
  have q2 := frameSign_mul_self Φ Z₂ V
  have q4 := frameSign_mul_self Φ (2 • C.κ) V'
  have hPV := unitPowerProduct_sub (fun W => u W * CanonicalSignUnit Φ W) Z V
  have hPV' := unitPowerProduct_sub (fun W => u W * CanonicalSignUnit Φ W) Z V'
  simp only [Units.val_mul, canonicalSignUnit_val] at hPV hPV'
  set w := sg Φ (2 • C.κ) V
  set w' := sg Φ (2 • C.κ) V'
  set a1 := C.cf V (Φ.t V) (Z V) h
  set b1 := C.cf V (Φ.t V) (Z₂ V) h₂
  set a2 := C.cf V' (Φ.t V') (Z V') h
  set b2 := C.cf V' (Φ.t V') (Z₂ V') h₂
  set P := (UnitPowerProduct (fun W => u W * CanonicalSignUnit Φ W) Z : Ω)
  set PV := (UnitPowerProduct (fun W => u W * CanonicalSignUnit Φ W) (Z - C.pnt V) : Ω)
  set PV' := (UnitPowerProduct (fun W => u W * CanonicalSignUnit Φ W) (Z - C.pnt V') : Ω)
  have hsq : (sg Φ Z V * sg Φ Z₂ V) * (sg Φ Z V * sg Φ Z₂ V) = 1 := by
    linear_combination (sg Φ Z₂ V * sg Φ Z₂ V) * q1 + q2
  have hk : (sg Φ Z V * sg Φ Z₂ V) * w + (sg Φ Z V' * sg Φ Z₂ V') * w' = 0 := by
    linear_combination (-(sg Φ Z V' * sg Φ Z₂ V') * w') * hsq + ((sg Φ Z V * sg Φ Z₂ V) * w') * hs - ((sg Φ Z V * sg Φ Z₂ V) * w) * q4
  have key : (sg Φ Z V * sg Φ Z₂ V) * w * ((u V : Ω) * (a1 * b1)) = (sg Φ Z V' * sg Φ Z₂ V') * w' * ((u V' : Ω) * (a2 * b2)) := by
    linear_combination ((u V : Ω) * (a1 * b1)) * hk - (sg Φ Z V' * sg Φ Z₂ V') * w' * rel
  have hne0 : ((u V : Ω) * w) * ((u V' : Ω) * w') ≠ 0 := by
    have h1 : w ≠ 0 := left_ne_zero_of_mul_eq_one (frameSign_mul_self Φ (2 • C.κ) V)
    have h2 : w' ≠ 0 := left_ne_zero_of_mul_eq_one q4
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) h1) (mul_ne_zero (Units.ne_zero _) h2)
  apply mul_right_cancel₀ hne0
  linear_combination (sg Φ Z V * a1 * (sg Φ Z₂ V * b1) * ((u V : Ω) * w)) * hPV' -
    (sg Φ Z V' * a2 * (sg Φ Z₂ V' * b2) * ((u V' : Ω) * w')) * hPV + P * key

end Cv

end PadicSections.G.ThetaVarieties
