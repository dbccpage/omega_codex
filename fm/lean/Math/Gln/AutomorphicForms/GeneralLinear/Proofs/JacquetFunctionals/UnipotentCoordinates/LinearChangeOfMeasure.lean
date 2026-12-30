import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.LastColumnCell

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentLinearChangeOfMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

theorem main : ArchimedeanRankinSelberg.St_lin → HaarMeasureImageUnderLinearMap := by
  intro hlin 𝕜 _ _ _ μ m hμ g
  have h3 := (hlin 𝕜 μ hμ m 1).2.2.1 g
  let E : (Fin m → Fin 1 → 𝕜) → (Fin m → 𝕜) := fun x a => x a 0
  have hE : MeasurePreserving E (muM μ m 1) (Measure.pi fun _ : Fin m => μ) := by
    have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) 𝕜) (Measure.pi fun _ : Fin 1 => μ) μ := measurePreserving_funUnique μ (Fin 1)
    exact measurePreserving_pi (fun _ : Fin m => Measure.pi fun _ : Fin 1 => μ) (fun _ : Fin m => μ) (fun _ => h1)
  have hT : Measurable fun x : Fin m → Fin 1 → 𝕜 => of.symm (g.val * of x) := by
    refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
    show Measurable fun x : Fin m → Fin 1 → 𝕜 => (g.val * of x) a b
    simp only [Matrix.mul_apply, of_apply]
    exact Finset.measurable_sum _ fun c _ => measurable_const.mul ((measurable_pi_apply b).comp (measurable_pi_apply c))
  have hV : Measurable fun v : Fin m → 𝕜 => g.val.mulVec v := by
    refine measurable_pi_iff.mpr fun a => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun c _ => measurable_const.mul (measurable_pi_apply c)
  have hcomm : (fun v : Fin m → 𝕜 => g.val.mulVec v) ∘ E = E ∘ fun x : Fin m → Fin 1 → 𝕜 => of.symm (g.val * of x) := by
    funext x a
    show g.val.mulVec (E x) a = (g.val * of x) a 0
    rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rfl
  show (Measure.pi fun _ : Fin m => μ).map (fun v => g.val.mulVec v) = _
  rw [← hE.map_eq, Measure.map_map hV hE.measurable, hcomm, ← Measure.map_map hE.measurable hT, h3, Measure.map_smul (hf := hE.measurable.aemeasurable), pow_one]

end GeneralLinearForms.Proofs₂.UnipotentLinearChangeOfMeasure
