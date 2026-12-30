import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.CentralCharacterLocalLaws
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.UnramifiedCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalCentralDeterminant

variable {k : Type} [Field k] [NumberField k] {N : ℕ}

theorem finiteUnitIdele_eq_localIdele {K : DworkFamily.St.Fld} [NumberField K] (w : RamanujanSelberg.Pl K) (x : (w.adicCompletion K)ˣ) :
    ArtinGalois.AutomorphicHeckeAnalysis.Cen2.finitePlaceIdele w x = ArtinGaloisProofs.F8B_cen.loc w x := Units.ext rfl

section om
variable {φ : RamanujanSelberg.G k N → ℂ} {ω : (RamanujanSelberg.Ad k)ˣ → ℂ} (hω : ∀ z g, φ (RamanujanSelberg.blockScalarDiagonal N z * g) = ω z * φ g)
  {g0 : RamanujanSelberg.G k N} (h0 : φ g0 ≠ 0)
include hω h0

theorem centralCharacter_one : ω 1 = 1 := by
  have := hω 1 g0
  rw [ArtinGaloisProofs.F8B_cen.scalarGL_one₂, one_mul] at this
  exact (mul_eq_right₀ h0).1 this.symm

theorem centralCharacter_mul (z z' : (RamanujanSelberg.Ad k)ˣ) : ω (z * z') = ω z * ω z' := by
  have e := hω (z * z') g0
  rw [ArtinGaloisProofs.F8B_cen.scalarGL_mul₃, mul_assoc, hω, hω, ← mul_assoc] at e
  exact (mul_right_cancel₀ h0 e).symm

theorem centralCharacter_ne_zero₂ (z : (RamanujanSelberg.Ad k)ˣ) : ω z ≠ 0 := fun e => by
  have := centralCharacter_mul hω h0 z z⁻¹
  rw [mul_inv_cancel, centralCharacter_one hω h0, e, zero_mul] at this
  exact one_ne_zero this

def omU : (RamanujanSelberg.Ad k)ˣ →* ℂˣ where
  toFun z := Units.mk0 (ω z) (centralCharacter_ne_zero₂ hω h0 z)
  map_one' := Units.ext (centralCharacter_one hω h0)
  map_mul' z z' := Units.ext (centralCharacter_mul hω h0 z z')

theorem centralCharacterUnit_val (z : (RamanujanSelberg.Ad k)ˣ) : (omU hω h0 z : ℂ) = ω z := rfl

theorem centralCharacter_loc_unit_eq_one {w : RamanujanSelberg.Pl k} {a : Multiset ℂ} (hs : RamanujanSelberg.Sat w φ a) (u : (w.adicCompletionIntegers k)ˣ) :
    ω (ArtinGaloisProofs.F8B_cen.loc w (Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom u)) = 1 := by
  have hK : RamanujanSelberg.blockScalarDiagonal N (Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom u) ∈ RamanujanSelberg.KO w N := by
    refine ⟨RamanujanSelberg.blockScalarDiagonal N u, ?_⟩
    apply Units.ext
    ext i j
    simp [RamanujanSelberg.blockScalarDiagonal, Matrix.GeneralLinearGroup.map, Matrix.diagonal_apply]
  have e := hs.2.1 _ hK g0
  rw [ArtinGaloisProofs.F8B_cen.localEmbedding_scalarGL, ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm, hω] at e
  exact (mul_eq_right₀ h0).1 e

end om
end ArtinGaloisProofs.LocalCentralDeterminant
