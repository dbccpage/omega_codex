import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
set_option autoImplicit false
noncomputable section
open NumberField InfinitePlace IsDedekindDomain
namespace ArtinGaloisProofs.HeckeCharacterExtension₂
variable {F : Type} [Field F] [NumberField F]

def e1 : (RamanujanSelberg.Ad F)ˣ ≃ₜ* (InfiniteAdeleRing F)ˣ × (FiniteAdeleRing (𝓞 F) F)ˣ where
  toMulEquiv := MulEquiv.prodUnits (M := InfiniteAdeleRing F) (N := FiniteAdeleRing (𝓞 F) F)
  continuous_toFun := (Homeomorph.prodUnits (α := InfiniteAdeleRing F) (β := FiniteAdeleRing (𝓞 F) F)).continuous
  continuous_invFun := (Homeomorph.prodUnits (α := InfiniteAdeleRing F) (β := FiniteAdeleRing (𝓞 F) F)).symm.continuous

def eR (w : AutomorphicRepresentationsGL.RP F) : w.1.Completion ≃ₜ* ℝ where
  toMulEquiv := (InfinitePlace.Completion.ringEquivRealOfIsReal w.2).toMulEquiv
  continuous_toFun := (InfinitePlace.Completion.isometryEquivRealOfIsReal w.2).continuous
  continuous_invFun := (InfinitePlace.Completion.isometryEquivRealOfIsReal w.2).symm.continuous

def eC (w : AutomorphicRepresentationsGL.CP F) : w.1.Completion ≃ₜ* ℂ where
  toMulEquiv := (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2).toMulEquiv
  continuous_toFun := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex w.2).continuous
  continuous_invFun := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex w.2).symm.continuous

def e2 : (InfiniteAdeleRing F)ˣ ≃ₜ* ((v : InfinitePlace F) → (v.Completion)ˣ) := ContinuousMulEquiv.piUnits

open Classical in
def e3 : (InfiniteAdeleRing F)ˣ ≃ₜ* (AutomorphicRepresentationsGL.RP F → ℝˣ) × (AutomorphicRepresentationsGL.CP F → ℂˣ) where
  toFun x := (fun w => Units.mapContinuousMulEquiv (eR w) (e2 x w.1),
    fun w => Units.mapContinuousMulEquiv (eC w) (e2 x w.1))
  invFun y := e2.symm fun v => if h : v.IsReal then
      (Units.mapContinuousMulEquiv (eR ⟨v, h⟩)).symm (y.1 ⟨v, h⟩)
    else (Units.mapContinuousMulEquiv (eC ⟨v, not_isReal_iff_isComplex.1 h⟩)).symm (y.2 ⟨v, not_isReal_iff_isComplex.1 h⟩)
  left_inv x := by
    apply e2.injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    funext v
    by_cases h : v.IsReal
    · simp only [dif_pos h, ContinuousMulEquiv.symm_apply_apply]
    · simp only [dif_neg h, ContinuousMulEquiv.symm_apply_apply]
  right_inv y := by
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · simp only [ContinuousMulEquiv.apply_symm_apply]
      rw [dif_pos w.2]
      exact ContinuousMulEquiv.apply_symm_apply _ _
    · have h : ¬ w.1.IsReal := not_isReal_iff_isComplex.2 w.2
      simp only [ContinuousMulEquiv.apply_symm_apply]
      rw [dif_neg h]
      exact ContinuousMulEquiv.apply_symm_apply _ _
  map_mul' x y := by
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_) <;>
      simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul]
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)
    · exact (Units.mapContinuousMulEquiv (eR w)).toHomeomorph.continuous.comp
        ((continuous_apply _).comp e2.toHomeomorph.continuous)
    · exact (Units.mapContinuousMulEquiv (eC w)).toHomeomorph.continuous.comp
        ((continuous_apply _).comp e2.toHomeomorph.continuous)
  continuous_invFun := by
    refine e2.symm.toHomeomorph.continuous.comp (continuous_pi fun v => ?_)
    by_cases h : v.IsReal
    · simp only [dif_pos h]
      exact (Units.mapContinuousMulEquiv (eR ⟨v, h⟩)).symm.toHomeomorph.continuous.comp
        ((continuous_apply _).comp continuous_fst)
    · simp only [dif_neg h]
      exact (Units.mapContinuousMulEquiv (eC ⟨v, not_isReal_iff_isComplex.1 h⟩)).symm.toHomeomorph.continuous.comp
        ((continuous_apply _).comp continuous_snd)

def Φ : (RamanujanSelberg.Ad F)ˣ ≃ₜ* AutomorphicRepresentationsGL.IdeleGroup₃ F where
  toFun x := (e3 (e1 x).1, (e1 x).2)
  invFun y := e1.symm (e3.symm y.1, y.2)
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by simp [map_mul]
  continuous_toFun := (e3.toHomeomorph.continuous.comp (continuous_fst.comp e1.toHomeomorph.continuous)).prodMk
    (continuous_snd.comp e1.toHomeomorph.continuous)
  continuous_invFun := e1.symm.toHomeomorph.continuous.comp
    ((e3.symm.toHomeomorph.continuous.comp continuous_fst).prodMk continuous_snd)

theorem Φ_rat (y : Fˣ) : Φ (Units.map (algebraMap F (RamanujanSelberg.Ad F)).toMonoidHom y) = AutomorphicRepresentationsGL.principalIdele₂ F y := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) (Units.ext ?_)
  · show InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 ((algebraMap F (InfiniteAdeleRing F) (y : F)) w.1) = _
    simp [AutomorphicRepresentationsGL.principalIdele₂, AutomorphicRepresentationsGL.reE]
  · show InfinitePlace.Completion.extensionEmbedding w.1 ((algebraMap F (InfiniteAdeleRing F) (y : F)) w.1) = _
    simp [AutomorphicRepresentationsGL.principalIdele₂, AutomorphicRepresentationsGL.coE]
  · rfl

end ArtinGaloisProofs.HeckeCharacterExtension₂
