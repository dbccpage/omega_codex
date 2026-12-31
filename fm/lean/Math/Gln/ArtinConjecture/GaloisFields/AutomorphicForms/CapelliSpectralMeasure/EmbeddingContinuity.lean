import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.IntegrationByPartsWords
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma exp_cont : Continuous (NormedSpace.exp : Matrix (Fin r) (Fin r) ℂ → Matrix (Fin r) (Fin r) ℂ) := by
  open scoped Norms.Operator in exact NormedSpace.exp_continuous

lemma cont_E (X : Matrix (Fin r) (Fin r) ℂ) : Continuous (fun t : ℝ => (Matrix.isUnit_exp ((t : ℂ) • X)).unit) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact exp_cont.comp (continuous_ofReal.smul continuous_const)
  · have e : (fun t : ℝ => ((Matrix.isUnit_exp ((t : ℂ) • X)).unit⁻¹ : GL (Fin r) ℂ).val) =
        fun t : ℝ => NormedSpace.exp (-((t : ℂ) • X)) := by
      funext t
      rw [Matrix.exp_neg, Matrix.coe_units_inv]
      rfl
    rw [e]
    exact exp_cont.comp (continuous_ofReal.smul continuous_const).neg

lemma E_add (X : Matrix (Fin r) (Fin r) ℂ) (s t : ℝ) :
    (Matrix.isUnit_exp (((s + t : ℝ) : ℂ) • X)).unit =
      (Matrix.isUnit_exp ((s : ℂ) • X)).unit * (Matrix.isUnit_exp ((t : ℂ) • X)).unit := by
  apply Units.ext
  show NormedSpace.exp (((s + t : ℝ) : ℂ) • X) = NormedSpace.exp ((s : ℂ) • X) * NormedSpace.exp ((t : ℂ) • X)
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left _ |>.smul_right _)]
  congr 1; push_cast; rw [add_smul]

end ArtinGaloisProofs.CapelliSmoothing

namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma cont_esymm (p : InfinitePlace k) :
    Continuous (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)).symm := by
  have e : ⇑(InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)).symm =
      ⇑(InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)).symm := by
    funext x
    apply (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)).injective
    rw [RingEquiv.apply_symm_apply]
    exact ((InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)).apply_symm_apply x).symm
  rw [e]
  exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)).symm.continuous

lemma continuous_archimedeanEmbedding₆ (p : InfinitePlace k) : Continuous (complexPlaceInclusion₂ p : GL (Fin r) ℂ → RamanujanSelberg.G k r) := by
  set e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)
  have hι : Continuous (fun x : ℂ => ((Pi.single (M := fun w : InfinitePlace k => w.Completion) p (e.symm x),
      (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) : RamanujanSelberg.Ad k)) :=
    ((continuous_single p).comp (cont_esymm p)).prodMk continuous_const
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_const.add ((Units.continuous_val.sub continuous_const).matrix_map hι)
  · have e2 : (fun g : GL (Fin r) ℂ => ((complexPlaceInclusion₂ p g)⁻¹ : RamanujanSelberg.G k r).val) = fun g => (complexPlaceInclusion₂ p g⁻¹).val := by
      funext g; rw [map_inv]
    rw [e2]
    exact continuous_const.add ((Units.continuous_coe_inv.sub continuous_const).matrix_map hι)

end ArtinGaloisProofs.CapelliSmoothing
