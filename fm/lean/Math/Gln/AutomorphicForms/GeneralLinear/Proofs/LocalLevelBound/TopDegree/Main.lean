import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.TopDegree.PairingOfSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelTopDegree
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalLevelBound GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LevelMeanOnSpan

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → LocalZetaFunction.TruncatedOperatorFiniteSum → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.St_cau → LocalZetaFunction.St_pi → LocalLevelBound.St_top := by
  intro hB lcF lcF2 hlin fsum levj clsp cau hpi k _ _ _ v μ _ m t δ e h φ₀ h₀ Φ hχ ht _ he hCl hyp
  have C := hB.cmp k (m + 1)
  have hδ : δ ≠ 0 := norm_pos_iff.1 hχ.pos
  obtain ⟨ω, hω, hAu⟩ := cau k ⟨m + 1, h, φ₀, h₀⟩ Φ {v} hCl
  have hAu' : ∀ a ∈ spn {v} Φ, Au ω a := hAu
  have hΦ : Φ ∈ spn {v} Φ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  obtain ⟨t₁, ht₁, hL₁⟩ := lev_cl (v := v) levj ⟨m + 1, h, φ₀, h₀⟩ Φ hCl
  have hL₁' : HasLevelAlong v (finitePlaceEmbedding v) t₁ Φ := hL₁
  obtain ⟨d, hd⟩ := Tp_eq_finsupp_sum (m := m) hB lcF lcF2 hlin fsum μ hχ (δ / t) t₁ ht₁
  set u : G k (m + 1) → ℂ := TopDegreeIntegral μ (finitePlaceEmbedding v) (δ / t) Φ with hu
  have hu' : u = fun g => ∑ z ∈ d.support, d z * Φ (g * finitePlaceEmbedding v (transposeInverse₃ z)) := funext fun g => hd _ (finitePlaceEmbedding v) Φ hL₁' g
  have huV : u ∈ spn {v} Φ := by rw [hu']; exact sum_mem C Φ Φ hΦ _ _ _
  suffices hz : u = 0 from fun g => congrFun hz g
  set D := DD (m := m) ht hδ with hD
  set ψ : G k (m + 1) → ℂ := fun g => u (g * finitePlaceEmbedding v D⁻¹) with hψ
  have hψV : ψ ∈ spn {v} Φ := translate_mem_translateSpan {v} Φ u _ (on_j C _) huV
  by_cases hψ0 : ψ = 0
  · funext g
    have := congrFun hψ0 (g * finitePlaceEmbedding v D)
    simpa [hψ, mul_assoc, ← map_mul] using this
  obtain ⟨t₀, ht₀, hL₀⟩ := lev_cl (v := v) levj ⟨m + 1, h, φ₀, h₀⟩ ψ (clsp k ⟨m + 1, h, φ₀, h₀⟩ Φ ψ {v} hCl hψV hψ0)
  have hL₀' : HasLevelAlong v (finitePlaceEmbedding v) t₀ ψ := hL₀
  have hPL : TruncatedCornerCharacter (m := m) v t ‖δ‖ ∈ TsF (v.adicCompletion k) (m + 1) := by
    have e1 : TruncatedCornerCharacter (m := m) v t ‖δ‖ = BoxCharacter₂ (fun x : v.adicCompletion k => psi (ev v x)) (fun b => if b = Fin.last m then ‖δ‖ / ‖t‖ else ‖δ‖) 1 (Fin.last m) := by
      funext x; simp only [TruncatedCornerCharacter, BoxCharacter₂, one_mul]
    rw [e1]
    refine Bx_mem_TsF (hB.bas k) lcF hχ _ (fun b => ?_) _ _
    split_ifs
    · exact div_pos hχ.pos (norm_pos_iff.2 ht)
    · exact hχ.pos
  obtain ⟨m₀, -, hm₀⟩ := fsum k v (m + 1) μ t₀ e ht₀ _ hPL
  have s1 : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedCornerCharacter v t ‖δ‖)) (TranslatedInnerProduct ψ Φ) 1 = 0 := by
    rw [hm₀ _ (finitePlaceEmbedding v) (TranslatedInnerProduct ψ Φ) (lev_pi Φ hL₀') 1, ← hyp ψ hψV]
    have e1 : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedCornerCharacter v t ‖δ‖)) ψ = fun g => ∑ z ∈ m₀.support, m₀ z * ψ (g * finitePlaceEmbedding v (id z)) := funext fun g => hm₀ _ (finitePlaceEmbedding v) ψ hL₀' g
    rw [e1, pairing_sum_translates hpi C h ω hω Φ hAu' ψ Φ hψV hΦ]
    simp only [one_mul, id]; rfl
  have s2 := integral_phase_diagonalTranslate_eq_zero hB lcF lcF2 hlin μ ht hδ e he (finitePlaceEmbedding v) (TranslatedInnerProduct ψ Φ) 1 s1
  have s3 : TopDegreeIntegral μ (finitePlaceEmbedding v) (δ / t) (TranslatedInnerProduct Φ u) 1 = 0 := by
    rw [← map_zero (starRingEnd ℂ), ← s2, ← integral_conj]
    unfold TopDegreeIntegral
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [conj_extendByZero]
    congr 1
    funext y
    have e2 : TranslatedInnerProduct ψ Φ (1 * finitePlaceEmbedding v y * finitePlaceEmbedding v D) = TranslatedInnerProduct u Φ (finitePlaceEmbedding v y) := by
      simp only [TranslatedInnerProduct, hψ, one_mul, mul_assoc, ← map_mul, mul_inv_cancel, mul_one]
    have e3 := (hpi k (m + 1) ω u u Φ h hω (hAu' u huV) (hAu' u huV) (hAu' Φ hΦ)).2.2.1 (finitePlaceEmbedding v y)
    split_ifs
    · rw [map_mul, e2, e3, one_mul, map_inv]
    · rw [map_zero]
  have s4 : TranslatedInnerProduct u u 1 = 0 := by
    rw [hd _ (finitePlaceEmbedding v) (TranslatedInnerProduct Φ u) (lev_pi u hL₁') 1] at s3
    have e5 := pairing_sum_translates hpi C h ω hω Φ hAu' Φ u hΦ huV (fun z => d z) transposeInverse₃ d.support
    rw [← hu'] at e5
    rw [e5]
    simp only [one_mul] at s3
    exact s3
  exact (hpi k (m + 1) ω u u u h hω (hAu' u huV) (hAu' u huV) (hAu' u huV)).2.2.2.2.1 s4

end GeneralLinearForms.Proofs₂.LocalLevelTopDegree
