import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.Moduli

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.CongruenceSubgroupWeakApproximation → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.RankinSelbergSumInvariance → SymmetricFunctions.St_cos → St_blk → WhittakerProductGauge → SphericalWhittakerInvariance → WhittakerSeriesConvergence → WhittakerSeriesTranslates → GluingHypothesesOfTranslates := by
  intro hb hwap hwl hinvP hcos hblk hgwF hshK hsmA hsmB k _ _ _ _ m S u u' a sh shT ω a₁ b₁ m₀ x₀ 𝒢 hUn hu hu' hS ha₁ hb₁ hm₀ hx₀ h𝒢 heq
  have hUnT := unramified_insert_insert u u' hUn
  have KS := (hshK k (m + 1) 1 S a sh hUn hS.hs).1
  have KT := hshK k (m + 1) 1 _ a shT hUnT hS.hT
  have a' := wt_tr hb hwl ha₁ x₀
  have b' := wt_tr hb hwl hb₁ (transposeInverse₃ x₀)
  obtain ⟨M₁, hM₁, i₁⟩ := hinvP k m S 1 _ a'
  obtain ⟨M₂, hM₂, i₂⟩ := hinvP k m S (-1) _ b'
  obtain ⟨M, hM, hlt, hd, l1, l2⟩ := exists_deep_common_modulus (hb.bas k) (hb.cmp k (m + 1)) hwap S u u' m₀ x₀ hM₁ hM₂
  refine ⟨M, hM, hlt, fun w hw => ?_⟩
  have WCs : ∀ τ, IsWhittakerModerateUnderCentre 1 (w τ) := fun τ => ((h𝒢 w hw).1 τ).1
  have D : Dat S u u' a sh shT ω a₁ b₁ x₀ w :=
    ⟨hS, KS, (hgwF k (m + 1) S a sh w hUn hS.hs WCs).2.1, hsmA k m S a sh w (fun h => a₁ (h * x₀)) hUn hS.hs WCs a',
      hsmB k m S a sh w (fun h => b₁ (h * transposeInverse₃ x₀)) hUn hS.hs WCs b' fun x τ => ((h𝒢 _ ((h𝒢 w hw).2 x)).1 τ).1⟩
  exact unipotent_sum_periodic D hb hwl hblk hcos m₀ KT.1 KT.2 (fun τ => ((h𝒢 w hw).1 τ).2) i₁ i₂ hd l1 l2 hM.2.1
    (hgwF k (m + 1) _ a shT w hUnT hS.hT WCs).1.1 fun x h => heq _ ((h𝒢 w hw).2 fun τ => gr τ (jE x)) h

end GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
