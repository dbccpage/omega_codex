import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Fourier
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rows

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open MumfordTateTateForms MumfordTateTateForms.LG

variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ)

theorem sieg_iff : Sieg Ω ↔ IsPeriodMatrix Ω := .rfl

theorem normalizedPeriods_eq_periods : NormalizedPeriodMatrix Ω = periods Ω := rfl

theorem standardRiemannForm_eq_riemannForm (R : Type) [Ring R] : StandardAlternatingMatrix₂ R g = riemannForm R g := rfl

theorem thetaConstant_eq_theta : thetaConstantWithChar Ω = theta Ω := rfl

theorem x0_eq_coord (β : Quarter g) (x : Fin (g + g) → ℝ) : X0 Ω β x = coord Ω x β := by
  change ee _ * _ = Complex.exp (Real.pi * Complex.I * (RealAlternatingForm (ch β) x : ℝ)) * thetaConstantWithChar Ω (x + ch β)
  rw [ee]
  congr 2
  push_cast
  ring

theorem thetaCoordinate_eq_coord : LevelRing.Xv Ω = coord Ω := funext₂ fun _ _ => x0_eq_coord ..

theorem thetaNull_eq_null : LevelRing.nul Ω = null Ω := by
  ext β
  change theta Ω (fun i => ((β i : ℕ) : ℝ) / 4) = _
  simp [null, coord]

theorem thetaCharacteristic_eq_sum_quarterMatrix {Ω} (hΩ : IsPeriodMatrix Ω) (β : Quarter g) (z : Fin g → ℂ) :
    AH.hth Ω (ch β) z = ∑ a, quarterMatrix g β a * thetaSeries 16 Ω ((4⁻¹ : ℂ) • z) a :=
  (quarterMatrix_thetaSeries hΩ z β).symm

theorem siegelCondition_iff_hasGoodReduction {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) : LevelRing.BP ι Ω ↔ HasGoodReduction ι Ω := by
  rw [LevelRing.BP, thetaNull_eq_null, HasGoodReduction]

end MainClauses.AnabelianReciprocity.ProP.Family
