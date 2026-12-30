import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0

variable {p : ℕ} [Fact p.Prime]

theorem continuous_zc₃ : Continuous (GaussFieldAbelConverse.zc p) :=
  (AddMonoidHomClass.isometry_of_norm (GaussFieldAbelConverse.zc p) AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂).continuous

theorem padicComplex_chi_mul (σ τ : padicAbsGaloisGroup p) : chi p (σ * τ) = chi p σ * chi p τ := by
  simp [chi, map_mul]

theorem padicComplex_chi_one : chi p (1 : padicAbsGaloisGroup p) = 1 := by simp [chi]

theorem padicComplex_norm_chi (σ : padicAbsGaloisGroup p) : ‖chi p σ‖ = 1 := by
  rw [chi, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]
  exact PadicInt.isUnit_iff.mp (Units.isUnit _)

theorem padicComplex_chi_ne_zero (σ : padicAbsGaloisGroup p) : chi p σ ≠ 0 := fun h => by
  have := padicComplex_norm_chi σ; rw [h, norm_zero] at this; exact zero_ne_one this

theorem chi_zpow_norm (σ : padicAbsGaloisGroup p) (k : ℤ) : ‖chi p σ ^ k‖ = 1 := by
  rw [norm_zpow, padicComplex_norm_chi, one_zpow]

theorem padicGalois_smul_chi_zpow (g σ : padicAbsGaloisGroup p) (k : ℤ) : g • (chi p σ ^ k) = chi p σ ^ k := by
  rw [padicAbsGalois_smul_def, map_zpow₀]
  congr 1
  exact padicAbsGalois_smul_algebraMap g _

theorem continuous_chi_zpow (k : ℤ) : Continuous fun σ : padicAbsGaloisGroup p => chi p σ ^ k := by
  have h : Continuous fun σ : padicAbsGaloisGroup p => chi p σ := continuous_zc₃.comp padicCyclotomicChar_cont
  exact h.zpow₀ k fun σ => Or.inl (padicComplex_chi_ne_zero σ)

theorem zc_units_inv (u : ℤ_[p]ˣ) : GaussFieldAbelConverse.zc p ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = (GaussFieldAbelConverse.zc p u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])

theorem zc_padicCyclotomicChar_zpow (σ : padicAbsGaloisGroup p) (k : ℤ) :
    GaussFieldAbelConverse.zc p (((padicCyclotomicChar σ ^ k : ℤ_[p]ˣ) : ℤ_[p])) = chi p σ ^ k := by
  cases k with
  | ofNat n => simp [chi, map_pow]
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, zc_units_inv, Units.val_pow_eq_pow_val, map_pow]; rfl

end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
