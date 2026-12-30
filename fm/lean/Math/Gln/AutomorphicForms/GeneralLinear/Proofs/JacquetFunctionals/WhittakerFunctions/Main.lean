import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.WhittakerGrowth

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetWhittakerFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : SmoothNormPolynomialGrowth → ExponentListShiftRules → ArchimedeanWhittaker.St_lam → WhittakerContinuousEquivariant → WhittakerGaugeEstimate₂ → ArchimedeanWhittaker.St_wf := by
  intro hk3 hlst hlam hwc hwg 𝕜 _ _ _ μ n c hSD hc L
  have hl := hlam 𝕜 μ n c hSD hc
  refine ⟨fun f hf => ?_, hwg 𝕜 μ n c hSD hc hl L⟩
  obtain ⟨h1, h2⟩ := hwc 𝕜 μ n c hSD hl L f hf
  refine ⟨h1, h2, ?_⟩
  obtain ⟨r, M, K, A, hg⟩ := hwg 𝕜 μ n c hSD hc hl L 0
  have hII0 : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (auxiliaryItem₄ L (0 : Fin n → ℂ)) = NormalisedPrincipalSeries L := by
    refine (hlst n L 0 0 0 0).2.2.2.2.2.2 𝕜 _ fun i hi => ?_
    have := (hlst n L 0 0 0 0).2.1 ⟨i, hi⟩
    simp only [Pi.zero_apply, add_zero] at this
    exact this
  have hB : ∀ N, ∃ B, PBk (K N) f B := by
    intro N
    obtain ⟨_, _, h⟩ := hk3 𝕜 n L 0 (K N)
    exact (h L (fun i _ => by simp) f hf).1
  choose B hB using hB
  refine ⟨r, fun N => A N * B N, M, fun g C hC hg' => ?_⟩
  have := hg 0 (by simp) f (by rw [hII0]; exact hf) B hB g C hC hg'
  have e : Wf μ c (auxiliaryItem₄ L (0 : Fin n → ℂ)) f = Wf μ c L f := by
    funext x
    unfold Wf
    rw [← hl.nrm L]
  rw [e] at this
  exact this

end GeneralLinearForms.Proofs₂.JacquetWhittakerFunctions
