import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.HeckeCalculus
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex MeasureTheory
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.BoundedMeasurableKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem boundedMeasurable_mul₄ {X : Type} [MeasurableSpace X] {f g : X → ℂ} (hf : IsBoundedMeasurable₃ f) (hg : IsBoundedMeasurable₃ g) : IsBoundedMeasurable₃ (f * g) := by
  obtain ⟨hf1, B, hB⟩ := hf
  obtain ⟨hg1, C, hC⟩ := hg
  refine ⟨hf1.mul hg1, B * C, fun x => ?_⟩
  have h0 : 0 ≤ ‖g x‖ := norm_nonneg _
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB x)
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hB x) (hC x) h0 hB0

theorem boundedMeasurable_indicatorNeZero (F : Dat k → ℂ) (hF : IsBoundedMeasurable₃ F) : IsBoundedMeasurable₃ (indicatorNeZero F) := by
  refine ⟨?_, 1, fun x => ?_⟩
  · exact Measurable.ite (hF.1 (measurableSet_singleton 0)) measurable_const measurable_const
  · unfold indicatorNeZero; split_ifs <;> simp

theorem mul_ind (F : Dat k → ℂ) : F * indicatorNeZero F = F := by
  funext x; simp only [Pi.mul_apply, indicatorNeZero]; split_ifs with h <;> simp [h]

theorem eig_of_genEig (hG : GenEig) : Eig := by
  intro hSp hSat hGE hSp2 hKer hAp k _ _ _ r Z hr Sg n m β F hF hmβ hyp Φ Rop hcal w hw
  by_contra hne
  obtain ⟨x, hx, f, τ, hf, he, hf0, heq, hτ⟩ :=
    hG hSp hSat hGE hSp2 hKer hAp k r Z hr Sg n m β F hF hmβ Φ Rop hcal w hw hne
  exact hτ (hyp x hx f τ hf he hf0 heq)

theorem conclusion_of_calculus_of_eigenfunction (hC : Calc) (hE : Eig) : ArtinGalois.BaseChangeLemmaOfInputs.CKey := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.CKey
  intro hSp hSat hGE hSp2 hKer hAp
  unfold Key
  intro k _ _ _ r Z hr Sg n m β F hF hmβ hyp w w' ν d hw hw' hd
  obtain ⟨Φ, Rop, hcal⟩ := hC hSp hSat hSp2 hKer hAp k r Z hr Sg
  have hN := hE hSp hSat hGE hSp2 hKer hAp k r Z hr Sg n m β F hF hmβ hyp Φ Rop hcal w hw
  obtain ⟨hmul, hstar, hcomm, hrop, hsp⟩ := hcal
  set v := hw.2.2.2.toLp w
  have hR : ∀ i, Z.L2 Sg (Z.R (β i) w) := fun i => (hAp k r Z hr Sg w hw).1 (β i) (hmβ i).2
  have hterm : ∀ i, ∫ x, F x * m i x * d i x ∂ν i =
      inner ℂ (hw'.2.2.2.toLp w') (Φ F (Φ (m i) (Rop (β i) v))) := by
    intro i
    have h1 := hsp (Z.R (β i) w) w' (ν i) (d i) (F * m i) (hR i) hw' (hd i) (boundedMeasurable_mul₄ hF (hmβ i).1)
    rw [hmul F (m i) hF (hmβ i).1, hrop (β i) w hw (hR i).2.2.2 (hmβ i).2] at *
    simpa using h1
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← inner_sum, ← map_sum]
  have hzero : Φ F (∑ i, Φ (m i) (Rop (β i) v)) = 0 := by
    have hF1 : Φ F = Φ F * Φ (indicatorNeZero F) := by
      rw [← hmul F (indicatorNeZero F) hF (boundedMeasurable_indicatorNeZero F hF), mul_ind]
    have hsw : ∀ i, Φ (indicatorNeZero F) (Φ (m i) (Rop (β i) v)) = Φ (m i) (Rop (β i) (Φ (indicatorNeZero F) v)) := by
      intro i
      have e1 : Φ (indicatorNeZero F) * Φ (m i) = Φ (m i) * Φ (indicatorNeZero F) := by
        rw [← hmul _ _ (boundedMeasurable_indicatorNeZero F hF) (hmβ i).1, ← hmul _ _ (hmβ i).1 (boundedMeasurable_indicatorNeZero F hF), mul_comm]
      have e2 := (hcomm (β i) (indicatorNeZero F) (hmβ i).2 (boundedMeasurable_indicatorNeZero F hF)).eq
      have a1 := congrArg (fun T : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z => T (Rop (β i) v)) e1
      have a2 := congrArg (fun T : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z => T v) e2
      simp only [ContinuousLinearMap.mul_apply] at a1 a2
      rw [a1, ← a2]
    rw [hF1, ContinuousLinearMap.mul_apply, map_sum, Finset.sum_congr rfl (fun i _ => hsw i), hN, map_zero]
  rw [hzero, inner_zero_right]

theorem j_of_genEig (hG : GenEig) : J := by
  unfold J HeckeCalculusInput
  exact fun hC => conclusion_of_calculus_of_eigenfunction hC (eig_of_genEig hG)

end ArtinGaloisProofs.BoundedMeasurableKey
