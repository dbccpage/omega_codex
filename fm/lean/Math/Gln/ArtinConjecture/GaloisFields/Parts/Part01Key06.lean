import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.GeneralizedEigenfunctions
import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key04
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BoundedMeasurableKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ} [IsTotallyComplex k]

def Pt (a : LieAlgebraBasisIndex k r) (t : ℝ) : RamanujanSelberg.G k r := complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit

theorem der_eq (l : List (LieAlgebraBasisIndex k r)) (f : RamanujanSelberg.G k r → ℂ) : der l f = iteratedFlowDeriv Pt l f := rfl

theorem smo_iff_aSmo (f : RamanujanSelberg.G k r → ℂ) : IsSmoothAtInfinity₃ f ↔ IsSmoothAlongFlows Pt f := Iff.rfl

theorem Pt_add (a : LieAlgebraBasisIndex k r) (s t : ℝ) : Pt a (s + t) = Pt a s * Pt a t := by
  unfold Pt
  rw [← map_mul]
  congr 1
  ext : 1
  simp only [IsUnit.unit_spec, Units.val_mul]
  rw [Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ ((Commute.refl a.X).smul_left _ |>.smul_right _)

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem exp_cont (X : Matrix (Fin r) (Fin r) ℂ) : Continuous (fun t : ℝ => NormedSpace.exp ((t:ℂ) • X)) :=
  NormedSpace.exp_continuous.comp (by fun_prop)
end

theorem unit_cont (X : Matrix (Fin r) (Fin r) ℂ) :
    Continuous (fun t : ℝ => (Matrix.isUnit_exp ((t : ℂ) • X)).unit) := by
  rw [Units.continuous_iff]
  refine ⟨?_, ?_⟩
  · convert exp_cont X using 1
    funext t
    simp
  · have : (fun t : ℝ => (((Matrix.isUnit_exp ((t : ℂ) • X)).unit)⁻¹ : GL (Fin r) ℂ).val) =
        fun t : ℝ => NormedSpace.exp (((-t : ℝ) : ℂ) • X) := by
      funext t
      apply Units.inv_eq_of_mul_eq_one_right
      rw [IsUnit.unit_spec, ← Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left _ |>.smul_right _),
        ← add_smul, Complex.ofReal_neg, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    exact this ▸ (exp_cont X).comp continuous_neg


theorem esymm_cont (w : InfinitePlace k) (hv : w.IsComplex) :
    Continuous (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm :=
  (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).symm.continuous

theorem continuous_complexPlaceEmbedding₄ (w : InfinitePlace k) : Continuous (complexPlaceInclusion₂ (k := k) (r := r) w) := by
  unfold complexPlaceInclusion₂ RamanujanSelberg.infinitePlaceEmbedding RamanujanSelberg.emb
  apply Continuous.units_map
  refine continuous_const.add (Continuous.matrix_map (continuous_id.sub continuous_const) ?_)
  refine Continuous.prodMk ?_ continuous_const
  exact (continuous_single (A := fun w : InfinitePlace k => w.Completion) w).comp (esymm_cont w _)

theorem Pt_cont (a : LieAlgebraBasisIndex k r) : Continuous (Pt (k := k) a) := (continuous_complexPlaceEmbedding₄ a.1).comp (unit_cont a.X)

end ArtinGaloisProofs.BoundedMeasurableKey
