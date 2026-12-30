import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity
variable {x : LocalCorrespondence.LF}

theorem norm_one_iff {z : x.K} : ‖z‖ = 1 ↔ Valued.v z = 1 :=
  ⟨fun h => le_antisymm (Valued.toNormedField.norm_le_one_iff.mp h.le) (Valued.toNormedField.one_le_norm_iff.mp h.ge),
    fun h => le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr h.le) (Valued.toNormedField.one_le_norm_iff.mpr h.ge)⟩

def unrChar (c : ℂˣ) : x.Kˣ →* ℂˣ :=
  (zpowersHom ℂˣ c).comp ((WithZero.unitsWithZeroEquiv : (WithZero (Multiplicative ℤ))ˣ ≃* Multiplicative ℤ).toMonoidHom.comp
    (Units.map (Valued.v : Valuation x.K (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom))

theorem unrChar_unr (c : ℂˣ) : IsUnramifiedLocalCharacter (unrChar (x := x) c) := by
  intro z hz
  have : Units.map (Valued.v : Valuation x.K (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom z = 1 := by
    ext; simpa using norm_one_iff.1 hz
  simp only [unrChar, MonoidHom.comp_apply, this, map_one]

theorem unrChar_unif (c : ℂˣ) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : unrChar (x := x) c ϖ = c⁻¹ := by
  have : Units.map (Valued.v : Valuation x.K (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom ϖ =
      WithZero.unitsWithZeroEquiv.symm (Multiplicative.ofAdd (-1 : ℤ)) := by
    ext
    show Valued.v (ϖ : x.K) = _
    rw [show Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) from h]
    rfl
  show (zpowersHom ℂˣ c) (WithZero.unitsWithZeroEquiv (Units.map
    (Valued.v : Valuation x.K (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom ϖ)) = c⁻¹
  rw [this, MulEquiv.apply_symm_apply, zpowersHom_apply, toAdd_ofAdd, zpow_neg_one]

theorem unrChar_norm (c : ℂˣ) (hc : ‖(c : ℂ)‖ = 1) (z : x.Kˣ) : ‖((unrChar (x := x) c z : ℂˣ) : ℂ)‖ = 1 := by
  simp only [unrChar, MonoidHom.comp_apply, zpowersHom_apply, Units.val_zpow_eq_zpow_val, norm_zpow, hc, one_zpow]

theorem kOmega : KOmega := by
  intro x D u hu
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  refine ⟨unrChar (Units.mk0 u hu0)⁻¹, unrChar_unr _, ?_, unrChar_norm _ (by simp [hu])⟩
  rw [unrChar_unif _ D.unif, inv_inv]
  rfl
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
