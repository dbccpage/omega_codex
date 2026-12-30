import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma cast_realDegree_pos (𝕜 : Type) [RCLike 𝕜] : 0 < (dd 𝕜 : ℝ) := by
  have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
  exact_mod_cast this

lemma shiftList_congr (X Y : List CharacterEntry) (h : ∀ i < n, X.getD i 0 = Y.getD i 0) (z : Fin n → ℂ) : auxiliaryItem₄ X z = auxiliaryItem₄ Y z := by
  unfold auxiliaryItem₄
  congr 1
  funext i
  rw [h i i.2]

theorem main : ExponentListShiftRules → JacquetFunctionalDecay → LoweringOperatorIterate → FirstRowIntegralHolomorphic → ExtendedFunctionalEntire := by
  intro hlst hJb hsit hJhol 𝕜 _ _ _ μ n c ι _ w k p l l' hSD hc hS hl hX L v f hf hfII s₀
  have hget : ∀ (X : List CharacterEntry) (z : Fin (n + 1) → ℂ) (i : ℕ) (hi : i < n + 1), (auxiliaryItem₄ X z).getD i 0 = ((X.getD i 0).1, (X.getD i 0).2 + z ⟨i, hi⟩) :=
    fun X z i hi => (hlst (n + 1) X z 0 0 0).2.1 ⟨i, hi⟩
  set L₀ := auxiliaryItem₄ L (s₀ • v) with hL₀
  set R : ℝ := ‖v‖ with hR
  obtain ⟨N₀, C₀, a₀, hG⟩ := hJb 𝕜 μ n c l hl L₀ R (DegreeMulRankAddOne 𝕜 n)
  have hGd : Gd l L₀ R a₀ := ⟨N₀, C₀, hG⟩
  set A : ℕ := ⌈((L₀.getD n 0).2.re + R + a₀) * dd 𝕜⌉₊ with hA
  have hA1 : (L₀.getD n 0).2.re + R + a₀ ≤ (A : ℝ) / dd 𝕜 := by
    rw [le_div_iff₀ (cast_realDegree_pos 𝕜)]
    exact Nat.le_ceil _
  set e : CharacterEntry := -(A : ℤ) • tau 𝕜 with he
  have he2 : e.2.re = -((A : ℝ) / dd 𝕜) := by
    have e0 : e.2 = ((-((A : ℝ) / dd 𝕜) : ℝ) : ℂ) := by
      show (-(A : ℤ)) • (1 / (dd 𝕜 : ℂ)) = _
      rw [zsmul_eq_mul]; push_cast; ring
    rw [e0, Complex.ofReal_re]
  clear_value e
  set L' := sh1 L n e with hL'
  have hE : ∀ (X : List CharacterEntry), ∀ i < n, (sh1 X n e).getD i 0 = X.getD i 0 := fun X => (hlst n X 0 0 e 0).2.2.2.2.1
  have hDn : ∀ X : List CharacterEntry, (sh1 X n e).getD n 0 = X.getD n 0 + e := fun X => (hlst n X 0 0 e 0).2.2.2.1
  have hdiff : ∀ s ∈ Metric.ball s₀ 1, ∀ i : Fin (n + 1), ‖s * v i - s₀ * v i‖ ≤ R := by
    intro s hs i
    rw [← sub_mul, norm_mul]
    have h1 : ‖s - s₀‖ ≤ 1 := by have := hs; rw [Metric.mem_ball, dist_eq_norm] at this; exact this.le
    calc ‖s - s₀‖ * ‖v i‖ ≤ 1 * ‖v‖ := mul_le_mul h1 (norm_le_pi_norm v i) (norm_nonneg _) zero_le_one
      _ = R := one_mul _
  have hNrM : ∀ s ∈ Metric.ball s₀ 1, IsNearExponentList n L₀ R (auxiliaryItem₄ L (s • v)) := by
    intro s hs i hi
    rw [hget L _ i (Nat.lt_succ_of_lt hi), hL₀, hget L _ i (Nat.lt_succ_of_lt hi)]
    refine ⟨rfl, ?_⟩
    have := hdiff s hs ⟨i, Nat.lt_succ_of_lt hi⟩
    simpa [Pi.smul_apply, smul_eq_mul] using this
  have hMn : ∀ s ∈ Metric.ball s₀ 1, ((auxiliaryItem₄ L (s • v)).getD n 0).2.re ≤ (L₀.getD n 0).2.re + R := by
    intro s hs
    rw [hget L _ n (Nat.lt_succ_self n), hL₀, hget L _ n (Nat.lt_succ_self n)]
    have h1 := (Complex.re_le_norm _).trans (hdiff s hs ⟨n, Nat.lt_succ_self n⟩)
    simp only [Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.sub_re] at h1 ⊢
    linarith
  have hsame : ∀ s : ℂ, ∀ i < n + 1, (auxiliaryItem₄ L' (s • v)).getD i 0 = (sh1 (auxiliaryItem₄ L (s • v)) n e).getD i 0 := by
    intro s i hi
    rw [hget L' _ i hi]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · rw [hE L i h, hE (auxiliaryItem₄ L (s • v)) i h, hget L _ i hi]
    · subst h
      rw [hDn L, hDn (auxiliaryItem₄ L (s • v)), hget L _ i hi]
      refine Prod.ext ?_ ?_
      · rfl
      · show (L.getD i 0).2 + e.2 + _ = (L.getD i 0).2 + _ + e.2
        ring
  have hII : ∀ s : ℂ, NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) (auxiliaryItem₄ L' (s • v)) = NormalisedPrincipalSeries (sh1 (auxiliaryItem₄ L (s • v)) n e) := fun s =>
    (hlst (n + 1) (sh1 (auxiliaryItem₄ L (s • v)) n e) 0 0 0 0).2.2.2.2.2.2 𝕜 _ (hsame s)
  have hll : ∀ s : ℂ, l (auxiliaryItem₄ L' (s • v)) = l (auxiliaryItem₄ L (s • v)) := by
    intro s
    rw [hl.nrm (auxiliaryItem₄ L' (s • v)), hl.nrm (auxiliaryItem₄ L (s • v))]
    congr 1
    exact shiftList_congr _ _ (fun i hi => by rw [hsame s i (Nat.lt_succ_of_lt hi), hE _ i hi]) _
  have hHS : HS f := ⟨hf, fun s => (hfII s).1⟩
  have hF := (hsit 𝕜 n (c0 c) ι w k p hS L A).2.2.2 v f hHS hfII
  have hFII : ∀ s : ℂ, LoweringIterate w k p (auxiliaryItem₄ L (s • v)) A (f s) ∈ NormalisedPrincipalSeries (n := n + 1) (auxiliaryItem₄ L' (s • v)) := by
    intro s
    rw [hII s, he]
    exact (hsit 𝕜 n (c0 c) ι w k p hS (auxiliaryItem₄ L (s • v)) A).1 (f s) (hfII s)
  have hD := hJhol 𝕜 μ n c l hSD hl L' v _ hF hFII s₀ 1 N₀ C₀ one_pos (by
    intro s hs g hg B hB x
    refine hG _ ?_ ?_ g hg B hB x
    · intro i hi
      rw [hsame s i (Nat.lt_succ_of_lt hi), hE _ i hi]
      exact hNrM s hs i hi
    · rw [hsame s n (Nat.lt_succ_self n), hDn, Prod.snd_add, Complex.add_re, he2]
      have := hMn s hs
      linarith)
  refine hD.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds s₀ one_pos] with s hs
  rw [hX.2 L₀ R a₀ hGd _ (hNrM s hs) A (by have := hMn s hs; linarith) (f s) (hfII s), hll s]
  rfl

end GeneralLinearForms.Proofs₂.JacquetFunctionalHolomorphy
