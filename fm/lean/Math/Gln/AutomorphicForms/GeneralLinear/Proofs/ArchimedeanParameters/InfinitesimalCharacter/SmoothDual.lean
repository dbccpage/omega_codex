import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.FormOperations.Dual
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.HaarMeasure.Unimodularity

open Filter Matrix MeasureTheory RamanujanSelberg
open scoped Classical ContDiff BoundedContinuousFunction Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothDualInfinitesimalCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def trL : Matrix (Fin n) (Fin n) (EE k) →L[ℝ] Matrix (Fin n) (Fin n) (EE k) :=
  ⟨(Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ (EE k)).toLinearMap, Continuous.matrix_transpose continuous_id⟩

def TT : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n :=
  BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨transposeInverse₃, GeneralLinearForms.Proofs₂.AdelicGLUnimodular.continuous_invTranspose₅⟩

lemma orb_unit (w : AdelicBoundedContinuous k n) (u : GL (Fin n) (EE k)) (z : Matrix (Fin n) (Fin n) (EE k)) (hz : z = u.val) : orb w z = RightTranslationOperator₂ (jE u) w := by
  subst hz
  unfold orb
  rw [dif_pos u.isUnit]
  congr 2
  exact Units.ext rfl

lemma key (v v' : AdelicBoundedContinuous k n) (h : ∀ g, v' g = v (transposeInverse₃ g)) (u : GL (Fin n) (EE k)) :
    orb v' u.val = TT (orb v (trL (Ring.inverse u.val))) := by
  rw [orb_unit v' u _ rfl, orb_unit v (transposeInverse₃ u) _ (by rw [Ring.inverse_unit]; rfl)]
  ext g
  show v' (g * jE u) = v (transposeInverse₃ g * jE (transposeInverse₃ u))
  have e : transposeInverse₃ (jE u : G k n) = jE (transposeInverse₃ u) := GeneralLinearForms.Proofs₂.WhittakerTransposeInverse.transpose_inv_embedding _ u
  rw [h, GeneralLinearForms.Proofs₂.AdelicGLUnimodular.invTranspose_map_mul, e]

theorem main : ReductionTheory.ReductionTheoryDef5 → InverseTransposeVectorSmooth := by
  intro _ k _ _ n v v' h hv
  unfold IsSmoothVector₃ at hv ⊢
  have h1 : ContDiffOn ℝ ∞ (fun y : Matrix (Fin n) (Fin n) (EE k) => trL (Ring.inverse y)) {y | IsUnit y} := fun y hy =>
    (trL.contDiff.contDiffAt.comp y (by have := contDiffAt_ringInverse (n := ∞) ℝ hy.unit; rwa [hy.unit_spec] at this)).contDiffWithinAt
  have h2 : Set.MapsTo (fun y : Matrix (Fin n) (Fin n) (EE k) => trL (Ring.inverse y)) {y | IsUnit y} {y | IsUnit y} := fun y hy => by
    obtain ⟨u, rfl⟩ := hy
    exact ⟨transposeInverse₃ u, by simp only [Ring.inverse_unit]; rfl⟩
  refine (((TT (k := k) (n := n)).restrictScalars ℝ).contDiff.comp_contDiffOn (hv.comp h1 h2)).congr fun y hy => ?_
  obtain ⟨u, rfl⟩ := hy
  exact key v v' h u

end GeneralLinearForms.Proofs₂.SmoothDualInfinitesimalCharacter
