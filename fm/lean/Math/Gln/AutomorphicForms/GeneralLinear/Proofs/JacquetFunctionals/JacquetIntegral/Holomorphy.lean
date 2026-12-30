import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetIntegral.Continuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Transitivity.ShiftedExponents

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : St_res → ExponentListShiftRules → St_k2 → JapaneseBracketWeightIntegrable → St_hint → RestrictionFunctionalDerivative → FirstRowIntegralHolomorphic := by
  intro rs lst k2 nxi hint dres 𝕜 _ _ _ μ n c l hμ hl L v F hF hFI s₀ ε N C e0 hdec
  let v' : Fin n → ℂ := fun i => v i.castSucc
  have g1 : ∀ (s : ℂ) (i : Fin n), (auxiliaryItem₄ L (s • v)).getD i.val 0 = ((L.getD i.val 0).1, (L.getD i.val 0).2 + s * v i.castSucc) := fun s i =>
    (lst (n + 1) L (s • v) 0 0 0).2.1 i.castSucc
  have g2 : ∀ (s : ℂ) (i : Fin n), (auxiliaryItem₄ L (s • v')).getD i.val 0 = ((L.getD i.val 0).1, (L.getD i.val 0).2 + s * v i.castSucc) := fun s i =>
    (lst n L (s • v') 0 0 0).2.1 i
  have E1 : ∀ s : ℂ, auxiliaryItem₄ (auxiliaryItem₄ L (s • v)) (0 : Fin n → ℂ) = auxiliaryItem₄ L (s • v') := by
    intro s
    unfold auxiliaryItem₄
    congr 1
    funext i
    have := g1 s i
    unfold auxiliaryItem₄ at this
    rw [this]
    simp [v']
  have E2 : ∀ s : ℂ, l (auxiliaryItem₄ L (s • v)) = l (auxiliaryItem₄ L (s • v')) := fun s => by rw [hl.nrm, E1]
  have E3 : ∀ s : ℂ, NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (auxiliaryItem₄ L (s • v)) = NormalisedPrincipalSeries (auxiliaryItem₄ L (s • v')) := fun s =>
    (lst n (auxiliaryItem₄ L (s • v')) 0 0 0 0).2.2.2.2.2.2 𝕜 _ fun i hi => by rw [g1 s ⟨i, hi⟩, g2 s ⟨i, hi⟩]
  have ctk : ∀ s : ℂ, Ctk (NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (auxiliaryItem₄ L (s • v))) (l (auxiliaryItem₄ L (s • v))) := by
    intro s
    obtain ⟨N', C', h⟩ := hl.cts (auxiliaryItem₄ L (s • v)) 0
    refine ⟨N', C', fun f hf B hB => ?_⟩
    have := h 0 (by simp) f (by rw [E1, ← E3]; exact hf) B hB
    rwa [← hl.nrm] at this
  obtain ⟨B₀, hB₀⟩ := JacquetFunctionalTransitivity.exists_PBk_on_ball k2 F hF.1 N s₀
  have sub1 : ∀ s ∈ Metric.ball s₀ (min ε 1), s ∈ Metric.ball s₀ ε := fun s hs => Metric.ball_subset_ball (min_le_left _ _) hs
  have sub2 : ∀ s ∈ Metric.ball s₀ (min ε 1), s ∈ Metric.ball s₀ 1 := fun s hs => Metric.ball_subset_ball (min_le_right _ _) hs
  refine hint (Fin n → 𝕜) (Measure.pi fun _ => μ) (fun x s => l (auxiliaryItem₄ L (s • v)) (JacquetFunctionals.res (F s) x) * ek (-(c * SymmetricFunctions.sup 0 (ur x)))) (fun x => C * B₀ * nx x ^ (-DegreeMulRankAddOne 𝕜 n)) s₀ (min ε 1)
    (lt_min e0 one_pos) ((JacquetIntegralContinuity.integrable_normWeight_rpow_neg μ (nxi 𝕜 μ n hμ.1)).const_mul _) ?_ ?_ ?_
  · intro s _
    exact ((dres 𝕜 n _ _ (ctk s) (F s) (hFI s)).1.mul (JacquetIntegralContinuity.continuous_addChar_superdiagonal_rowUnipotent c)).aestronglyMeasurable
  · intro x
    have := hl.hol L v' (fun s => JacquetFunctionals.res (F s) x) ((rs 𝕜 n L x).2 F hF).1 (fun s => by rw [← E3]; exact (rs 𝕜 n _ x).1 _ (hFI s))
    simp only [E2]
    exact (this.mul_const _).differentiableOn
  · intro x s hs
    rw [norm_mul, JacquetIntegralContinuity.norm_addChar_eq_one₃, mul_one]
    exact hdec s (sub1 s hs) (F s) (hFI s) B₀ (hB₀ s (sub2 s hs)) x

end GeneralLinearForms.Proofs₂.JacquetIntegralHolomorphy
