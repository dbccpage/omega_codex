import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.GlobalUnfolding
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.IdeleNormCharacters
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnfolding
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding Matrix ArtinGalois.AutomorphicAnalyticInputs NumberField.InfinitePlace NumberField.InfinitePlace.Completion

theorem absDet_eq_ideleNorm_det {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (a : RamanujanSelberg.G k N) :
    ab a = ArtinGaloisProofs.IdeleNormCharacters₂.nA (Matrix.GeneralLinearGroup.det a) := by
  rw [ab, ArtinGaloisProofs.IdeleNormCharacters₂.nA, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    have hw : IsComplex w := IsTotallyComplex.isComplex w
    rw [hw.mult_eq_two]
    let φ : RamanujanSelberg.Ad k →+* ℂ := (ringEquivComplexOfIsComplex hw : w.Completion →+* ℂ).comp
      ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))
    have h1 : (cI w a).det = φ a.val.det := by
      rw [RingHom.map_det]; rfl
    rw [h1]
    congr 1
    show ‖extensionEmbedding w (a.val.det.1 w)‖ = ‖(Matrix.GeneralLinearGroup.det a).val.1 w‖
    rw [(isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]
    rfl
  · unfold AutomorphicRepresentationsGL.abF localAbsDet
    refine finprod_congr fun w => ?_
    let π : RamanujanSelberg.Ad k →+* w.adicCompletion k :=
      { toFun := fun a => a.2 w, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h1 : (cpt w a).val.det = π a.val.det := by
      rw [RingHom.map_det]; rfl
    rw [h1]
    rfl

theorem absDet_rational_mul (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) :
    ∀ γ ∈ RationalGeneralLinear k N, ∀ x : RamanujanSelberg.G k N, ab (γ * x) = ab x := by
  rintro _ ⟨γ, rfl⟩ x
  rw [absDet_eq_ideleNorm_det, absDet_eq_ideleNorm_det, map_mul, ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_mul₅]
  have : Matrix.GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ) =
      Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom (Matrix.GeneralLinearGroup.det γ) := by
    ext1
    simp [RingHom.map_det]
  rw [this, ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_algebraMap_eq_one, one_mul]
end ArtinGaloisProofs.MeanTestUnfolding
