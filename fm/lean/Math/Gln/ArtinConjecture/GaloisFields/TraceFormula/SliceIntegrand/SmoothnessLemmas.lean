import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceIntegrand.InfinitePlacesProduct
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceIntegrand.PointwiseReduction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix NumberField
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.BlockRightDerivatives
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.SD ArtinGalois.AutomorphicHeckeAnalysis.SlicePointwiseRegularity
open ArtinGaloisProofs.ThetaRegularity ArtinGaloisProofs.ArchimedeanLieRegularity

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k]

theorem sum_norm_unipotent_row_le (g : GlobalChoices k) {N r : ℕ} (hr : r ≤ N) (b : SliceIntegrationDomain g N r) (w : InfinitePlace k) (j : Fin r) :
    ∑ q, ‖cI w (uu g N r b) (Fin.castLE hr j) q‖ ≤ ArchimedeanRowSize g N r b := by
  unfold ArchimedeanRowSize
  have h1 : ∑ q, ‖cI w (uu g N r b) (Fin.castLE hr j) q‖ =
      ∑ c : Fin N, (if (Fin.castLE hr j).val < r then ‖cI w (uu g N r b) (Fin.castLE hr j) c‖ else 0) := by
    simp [j.2]
  rw [h1]
  refine le_trans ?_ (Finset.single_le_sum (f := fun w' : InfinitePlace k => ∑ i : Fin N, ∑ c : Fin N,
    if i.val < r then ‖cI w' (uu g N r b) i c‖ else 0) (fun w' _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun c _ => by split_ifs <;> simp) (Finset.mem_univ w))
  exact Finset.single_le_sum (f := fun i : Fin N => ∑ c : Fin N,
    if i.val < r then ‖cI w (uu g N r b) i c‖ else 0) (fun i _ => Finset.sum_nonneg fun c _ => by
      split_ifs <;> simp) (Finset.mem_univ _)

theorem archComponent_mul_conj_eq_one (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N : ℕ} {s : RamanujanSelberg.G k N} (hs : g.InAdelicSymmetricSpace s) (w : InfinitePlace k) :
    cI w s * (cI w s).map star = 1 := by
  have hs' : s * g.bar s = 1 := hs
  rw [← archComponent_bar_eq_map_star hcs g, ← ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_mul, hs', ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_one]

end ArtinGaloisProofs.BlockRightDerivatives
