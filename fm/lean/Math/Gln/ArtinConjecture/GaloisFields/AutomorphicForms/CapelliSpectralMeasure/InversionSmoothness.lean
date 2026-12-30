import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.ConvolutionTestFunction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.FiniteArchimedeanFactors
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
def TestDerivativesSmoothAfterInv : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (α : RamanujanSelberg.G k r → ℂ) (s : List (ℂ × List (LieAlgebraBasisIndex k r))),
  IsAdelicTestFunction₂ Sg α → IsSmoothAtInfinity₃ (fun g => (s.map fun q => q.1 * der q.2 α g⁻¹).sum)
end ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma tsupport_der (φ : RamanujanSelberg.G k r → ℂ) : ∀ l : List (LieAlgebraBasisIndex k r), tsupport (der l φ) ⊆ tsupport φ := by
  intro l
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    refine (closure_minimal (fun y hy => ?_) (isClosed_tsupport _)).trans ih
    by_contra hn
    exact hy (der1_zero a (der l φ) y hn)

lemma der_left_invariant (f : RamanujanSelberg.G k r → ℂ) (v : RamanujanSelberg.G k r) (hv : ∀ y, f (v * y) = f y) :
    ∀ (l : List (LieAlgebraBasisIndex k r)) y, der l f (v * y) = der l f y := by
  intro l
  induction l with
  | nil => exact hv
  | cons a l ih =>
    intro y
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l f) (v * y) = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l f) y
    unfold RamanujanSelberg.lie
    congr 1; funext t
    rw [mul_assoc, ih]

lemma derivativeWord_right_invariant (f : RamanujanSelberg.G k r → ℂ) (u : RamanujanSelberg.G k r) (hu : ∀ i j, (u.val i j).1 = if i = j then 1 else 0)
    (hf : ∀ g, f (g * u) = f g) : ∀ (l : List (LieAlgebraBasisIndex k r)) g, der l f (g * u) = der l f g := by
  intro l
  induction l with
  | nil => exact hf
  | cons a l ih =>
    intro g
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l f) (g * u) = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l f) g
    unfold RamanujanSelberg.lie
    congr 1; funext t
    rw [mul_assoc, comm_lev u hu, ← mul_assoc, ih]

lemma localComponent_archimedeanEmbedding_eq_one (v : RamanujanSelberg.Pl k) (w : InfinitePlace k) (y : GL (Fin r) ℂ) : cpt v (complexPlaceInclusion₂ w y : RamanujanSelberg.G k r) = 1 := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  show ((complexPlaceInclusion₂ w y : RamanujanSelberg.G k r).val i j).2 v = (1 : Matrix (Fin r) (Fin r) (v.adicCompletion k)) i j
  rw [ArtinGaloisProofs.EigenfunctionModule₂.complexPlaceEmbedding_finite_entry, Matrix.one_apply]
  split_ifs <;> rfl

lemma der_unit (φ : RamanujanSelberg.G k r → ℂ) (v : RamanujanSelberg.Pl k) (hφ : ∀ g, φ g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r) :
    ∀ (l : List (LieAlgebraBasisIndex k r)) g, der l φ g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r := by
  intro l
  induction l with
  | nil => exact hφ
  | cons a l ih =>
    intro g hg
    by_contra hc
    apply hg
    have hz : (fun t : ℝ => der l φ (g * ArchimedeanOneParameterSubgroup a t)) = fun _ => 0 := by
      funext t
      by_contra hne
      apply hc
      have := ih _ hne
      rwa [map_mul, show ArchimedeanOneParameterSubgroup a t = complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit from rfl, localComponent_archimedeanEmbedding_eq_one, mul_one] at this
    show deriv (fun t : ℝ => der l φ (g * ArchimedeanOneParameterSubgroup a t)) 0 = 0
    rw [hz]; simp

end ArtinGaloisProofs.CapelliSmoothing
