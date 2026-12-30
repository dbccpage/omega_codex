import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinTransform.InvariantMeasureDerivative
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.RankOneEigenvalues
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.DixmierMalliavin.DifferentialOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.Measurability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinIntegrationByParts₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SymmetricFunctions
open GeneralLinearForms.Proofs₂.MatrixDerivatives (Sm ex ex_zero ex_deriv vl mulL)
open GeneralLinearForms.Proofs₂.PeelingRankOne (ex_add lie_has)

variable {𝕜 : Type} [RCLike 𝕜]

def d1 (t : 𝕜ˣ) : GL (Fin 1) 𝕜 := dg fun _ => t
def uu (X : Matrix (Fin 1) (Fin 1) 𝕜) (s : ℝ) : 𝕜ˣ := dt (ex X s)

theorem dt_d1_eq_self (t : 𝕜ˣ) : dt (d1 t) = t := by
  apply Units.ext
  show (d1 t).val.det = t.val
  simp [d1, dg]

theorem ofUnit_detUnit_rankOne (g : GL (Fin 1) 𝕜) : d1 (dt g) = g := by
  apply Units.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  show (diagonal fun _ : Fin 1 => ((dt g : 𝕜ˣ) : 𝕜)) 0 0 = g.val 0 0
  have : ((dt g : 𝕜ˣ) : 𝕜) = g.val.det := rfl
  rw [this]; simp

theorem d1_mul (t : 𝕜ˣ) (X : Matrix (Fin 1) (Fin 1) 𝕜) (s : ℝ) : d1 (t * uu X s) = d1 t * ex X s := by
  rw [← ofUnit_detUnit_rankOne (d1 t * ex X s)]
  congr 1
  show _ = Matrix.GeneralLinearGroup.det (d1 t * ex X s)
  rw [map_mul]
  congr 1
  exact (dt_d1_eq_self t).symm

theorem d1_cont : Continuous (d1 : 𝕜ˣ → GL (Fin 1) 𝕜) := by
  rw [Units.continuous_iff]
  constructor
  · exact Continuous.matrix_diagonal (continuous_pi fun _ => Units.continuous_val)
  · exact Continuous.matrix_diagonal (continuous_pi fun _ => Units.continuous_val.comp continuous_inv)

theorem shift {k : ℝ → ℂ} {c : ℂ} {s : ℝ} (H : HasDerivAt (fun r => k (s + r)) c 0) : HasDerivAt k c s := by
  have H' : HasDerivAt (fun r => k (s + r)) c (s - s) := by rwa [sub_self]
  have := H'.comp_sub_const s s
  simpa using this

theorem continuous_toMatrix_exp (X : Matrix (Fin 1) (Fin 1) 𝕜) : Continuous fun s : ℝ => vl (ex X s) := by
  rw [continuous_iff_continuousAt]
  intro s
  have h1 : HasDerivAt (fun t : ℝ => vl (ex X s * ex X t)) (mulL (ex X s).val X) 0 :=
    (mulL (ex X s).val).hasFDerivAt.comp_hasDerivAt 0 (ex_deriv X)
  have h2 : ContinuousAt (fun t : ℝ => vl (ex X s * ex X t)) (s - s) := by rw [sub_self]; exact h1.continuousAt
  have h3 : ContinuousAt (fun r : ℝ => vl (ex X s * ex X (r - s))) s :=
    ContinuousAt.comp (f := fun r : ℝ => r - s) (g := fun t : ℝ => vl (ex X s * ex X t)) h2 (by fun_prop)
  refine h3.congr (Eventually.of_forall fun r => ?_)
  show vl (ex X s * ex X (r - s)) = vl (ex X r)
  rw [← ex_add]; congr 2; ring

theorem continuous_auxiliaryMap_rankOne (X : Matrix (Fin 1) (Fin 1) 𝕜) : Continuous (uu X) := by
  rw [Units.isEmbedding_val₀.continuous_iff]
  show Continuous fun s : ℝ => (Matrix.of (vl (ex X s))).det
  exact Continuous.matrix_det (continuous_toMatrix_exp X)

theorem hd {f : GL (Fin 1) 𝕜 → ℂ} (hf : Sm f) (X : Matrix (Fin 1) (Fin 1) 𝕜) (t : 𝕜ˣ) (s : ℝ) :
    HasDerivAt (fun r => f (d1 (t * uu X r))) (lie (MonoidHom.id _) X f (d1 (t * uu X s))) s := by
  apply shift
  have := lie_has hf X (d1 (t * uu X s))
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  show f (d1 (t * uu X (s + r))) = f (d1 (t * uu X s) * ex X r)
  rw [d1_mul, d1_mul, ex_add, mul_assoc]

theorem lie_mul {f f' : GL (Fin 1) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') (hm : Sm fun g => f g * f' g) (X : Matrix (Fin 1) (Fin 1) 𝕜)
    (g : GL (Fin 1) 𝕜) : lie (MonoidHom.id _) X (fun g => f g * f' g) g =
      lie (MonoidHom.id _) X f g * f' g + f g * lie (MonoidHom.id _) X f' g := by
  have h := (lie_has hf X g).mul (lie_has hf' X g)
  have h' := (lie_has hm X g).unique h
  simpa [ex_zero] using h'

end GeneralLinearForms.Proofs₂.MellinIntegrationByParts₂
