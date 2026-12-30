import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.SchwartzFunctions.TraceCharacter

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchwartzSliceAtZero
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : FourBlockAssemblyMeasure → OpenCellBlockIdentities → SchwartzPartialIntegral → SchwartzMulCharacter → St_fr → SliceLemmaAtZero := by
  intro hbq hcalg hsint hsek hfr 𝕜 _ _ _ μ hSD i l Ψ
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hμ := hSD.1
  have jM : ∀ a b, (muM μ a b).IsAddHaarMeasure := fun a b => by
    have j1 : (Measure.pi fun _ : Fin b => μ).IsAddHaarMeasure := inferInstance
    have j2 : SigmaFinite (Measure.pi fun _ : Fin b => μ) := inferInstance
    unfold muM; infer_instance
  have jS : ∀ a b, SigmaFinite (muM μ a b) := fun a b => by
    have : SigmaFinite (Measure.pi fun _ : Fin b => μ) := inferInstance
    unfold muM; infer_instance
  obtain ⟨⟨e, he⟩, hmp⟩ := hbq 𝕜 μ hμ i l
  let MA := Mx i 𝕜
  let MB := Fin i → Fin l → 𝕜
  let MC := Fin l → Fin i → 𝕜
  let MD := Mx l 𝕜
  let νW : Measure (((MC × MD) × MA) × MB) := (((muM μ l i).prod (muM μ l l)).prod (muM μ i i)).prod (muM μ i l)
  let ρL : (((MC × MD) × MA) × MB) ≃L[ℝ] MA × MB × MC × MD :=
    ((ContinuousLinearEquiv.prodAssoc ℝ (MC × MD) MA MB).trans (ContinuousLinearEquiv.prodComm ℝ (MC × MD) (MA × MB))).trans
      (ContinuousLinearEquiv.prodAssoc ℝ MA MB (MC × MD))
  let HL : (((MC × MD) × MA) × MB) ≃L[ℝ] Mx (i + l) 𝕜 := ρL.trans e
  have hHL : ∀ w, HL w = bq w.1.2 w.2 w.1.1.1 w.1.1.2 := fun w => he _
  have hH : MeasurePreserving HL νW (muM μ (i + l) (i + l)) := by
    have q1 : MeasurePreserving (MeasurableEquiv.prodAssoc : ((MC × MD) × MA) × MB ≃ᵐ _) νW
      (((muM μ l i).prod (muM μ l l)).prod ((muM μ i i).prod (muM μ i l))) := ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    have q2 : MeasurePreserving Prod.swap (((muM μ l i).prod (muM μ l l)).prod ((muM μ i i).prod (muM μ i l)))
      (((muM μ i i).prod (muM μ i l)).prod ((muM μ l i).prod (muM μ l l))) := Measure.measurePreserving_swap
    have q3 : MeasurePreserving (MeasurableEquiv.prodAssoc : (MA × MB) × (MC × MD) ≃ᵐ _)
      (((muM μ i i).prod (muM μ i l)).prod ((muM μ l i).prod (muM μ l l))) (fourBlockMeasure μ i l) := ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    have q := hmp.comp (q3.comp (q2.comp q1))
    have : (HL : _ → Mx (i + l) 𝕜) = _ := funext hHL
    rw [this]; exact q
  let Φ0 : 𝓢(((MC × MD) × MA) × MB, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ HL Ψ
  have h0 : ∀ w, Φ0 w = Ψ (bq w.1.2 w.2 w.1.1.1 w.1.1.2) := fun w => by rw [← hHL]; rfl
  obtain ⟨hi1, Φ1, h1⟩ := hsint ((MC × MD) × MA) MB (muM μ i l) Φ0
  let Jm : MA × MD →L[ℝ] (MC × MD) × MA :=
    ((0 : MA × MD →L[ℝ] MC).prod (ContinuousLinearMap.snd ℝ MA MD)).prod (ContinuousLinearMap.fst ℝ MA MD)
  have ha : AntilipschitzWith 1 Jm := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    show dist x y ≤ max (max (dist (0 : MC) 0) (dist x.2 y.2)) (dist x.1 y.1)
    rw [Prod.dist_eq]
    exact max_le (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _))
  let X : 𝓢(MA × MD, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ Jm.hasTemperateGrowth ha Φ1
  have hX : ∀ A D, X (A, D) = Φ1 ((0, D), A) := fun _ _ => rfl
  refine ⟨X, fun p => ?_, fun p => ?_⟩
  · have : (fun u => Ψ (cL p.1 u 0 p.2)) = fun u => Φ0 (((0, p.2), p.1), u) := funext fun u => by rw [cL0 hcalg, h0]
    rw [this]
    exact ⟨hi1 _, h1 _⟩
  obtain ⟨a, d⟩ := p
  obtain ⟨Φ2, h2⟩ := hsek _ Φ1 ((trL a).comp (ContinuousLinearMap.snd ℝ (MC × MD) MA))
  obtain ⟨-, Φ3, h3⟩ := hsint (MC × MD) MA (muM μ i i) Φ2
  obtain ⟨Φ4, h4⟩ := hsek _ Φ3 ((trL d).comp (ContinuousLinearMap.snd ℝ MC MD))
  obtain ⟨-, G, hG⟩ := hsint MC MD (muM μ l l) Φ4
  obtain ⟨G', hG', hinv⟩ := hfr 𝕜 μ hSD l i G
  have h2' : ∀ w, Φ2 w = Φ1 w * ek (of w.2 * of a).trace := fun w => by rw [h2, ← exp_trL_mul_I_eq_ek_trace]; rfl
  have h4' : ∀ w, Φ4 w = Φ3 w * ek (of w.2 * of d).trace := fun w => by rw [h4, ← exp_trL_mul_I_eq_ek_trace]; rfl
  have claim : ∀ u, MatrixFourierTransform₂ μ Ψ (cR a u 0 d) = G' u := by
    intro u
    obtain ⟨Ψf, hf⟩ := hsek _ Ψ (trL (bq a u 0 d))
    let Φf : (((MC × MD) × MA) × MB) → ℂ := Ψf ∘ HL
    have hf' : ∀ w, Φf w = Φ0 w * (ek (of w.1.2 * of a).trace * ek (of w.1.1.1 * of u).trace * ek (of w.1.1.2 * of d).trace) := fun w => by
      show Ψf (HL w) = _
      rw [hf, ← addChar_add_eq_mul, ← addChar_add_eq_mul, ← trace_fourBlock_mul_fourBlock w.1.2 w.2, ← hHL, ← exp_trL_mul_I_eq_ek_trace]; rfl
    have hfi : Integrable Φf νW := (hH.integrable_comp_emb HL.toHomeomorph.measurableEmbedding).2 Ψf.integrable
    have hc : (fun w => Ψ (HL w) * ek (of (HL w) * of (bq a u 0 d)).trace) = Φf := funext fun w => by
      show _ = Ψf (HL w)
      rw [hf, ← exp_trL_mul_I_eq_ek_trace]
    rw [cR0 hcalg, hG', Fr, MatrixFourierTransform₂, ← hH.integral_comp HL.toHomeomorph.measurableEmbedding, hc,
      integral_prod _ hfi, integral_prod _ hfi.integral_prod_left, integral_prod _ hfi.integral_prod_left.integral_prod_left]
    congr 1; funext c
    rw [hG, ← integral_mul_const]; congr 1; funext D
    rw [h4', h3, ← integral_mul_const, ← integral_mul_const]; congr 1; funext A
    rw [h2', h1, ← integral_mul_const, ← integral_mul_const, ← integral_mul_const]; congr 1; funext B
    rw [hf']; ring
  simp_rw [claim]
  refine ⟨G'.integrable, ?_⟩
  have e1 : ∫ u, G' u ∂muM μ i l = Fr μ G' 0 := by
    unfold Fr; congr 1; funext u
    have : (of (0 : Fin l → Fin i → 𝕜) : Matrix (Fin l) (Fin i) 𝕜) = 0 := rfl
    rw [this, Matrix.mul_zero, Matrix.trace_zero, addChar_zero₂, mul_one]
  rw [e1, hinv, neg_zero, hG]
  unfold BlockPairFourierTransform MatrixFourierTransform₂ FirstBlockFourierTransform MatrixFourierTransform₂
  congr 1; funext D
  rw [h4', h3]
  congr 2; funext A
  rw [h2']; rfl

end GeneralLinearForms.Proofs₂.SchwartzSliceAtZero
