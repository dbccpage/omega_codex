import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ShiftOperatorStability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : ExponentListShiftRules → LoweringOperatorIterate → St_step → St_stab := by
  intro hlst hsit hstep 𝕜 _ _ _ μ n c ι _ w k p l hSD hc hS hl L R a hG M hM A hA A' hA' f hf
  have hE : ∀ e : CharacterEntry, ∀ i < n, (sh1 M n e).getD i 0 = M.getD i 0 := fun e => (hlst n M 0 0 e 0).2.2.2.2.1
  have hDn : ∀ e : CharacterEntry, (sh1 M n e).getD n 0 = M.getD n 0 + e := fun e => (hlst n M 0 0 e 0).2.2.2.1
  have hIIn : ∀ e : CharacterEntry, NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (sh1 M n e) = NormalisedPrincipalSeries M := fun e => (hlst n M 0 0 e 0).2.2.2.2.2.2 𝕜 _ (hE e)
  have hlM : ∀ e : CharacterEntry, l (sh1 M n e) = l M := by
    intro e
    rw [hl.nrm (sh1 M n e), hl.nrm M, (hlst n M 0 0 e 0).2.2.1]
  have hII0 : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (auxiliaryItem₄ M (0 : Fin n → ℂ)) = NormalisedPrincipalSeries M := by
    refine (hlst n M 0 0 0 0).2.2.2.2.2.2 𝕜 _ fun i hi => ?_
    have := (hlst n M 0 0 0 0).2.1 ⟨i, hi⟩
    simp only [Pi.zero_apply, add_zero] at this
    exact this
  have hC : Ctk (NormalisedPrincipalSeries (n := n) M) (l M) := by
    obtain ⟨N, C, h⟩ := hl.cts M 0
    refine ⟨N, C, fun f hf B hB => ?_⟩
    have := h 0 (by simp) f (by rw [hII0]; exact hf) B hB
    rwa [← hl.nrm M] at this
  have hT : IsWhittakerFunctionalOn c (NormalisedPrincipalSeries (n := n) M) (l M) := hl.typ M
  obtain ⟨N, C, hGd⟩ := hG
  have hDc : ∀ B : ℕ, A ≤ B → HasRestrictionDecay (l M) (NormalisedPrincipalSeries (n := n + 1) (sh1 M n (-(B : ℤ) • tau 𝕜))) (DegreeMulRankAddOne 𝕜 n) := by
    intro B hB
    refine ⟨N, C, fun f hf b hb x => ?_⟩
    have h1 : IsNearExponentList n L R (sh1 M n (-(B : ℤ) • tau 𝕜)) := fun i hi => by rw [hE _ i hi]; exact hM i hi
    have h2 : ((sh1 M n (-(B : ℤ) • tau 𝕜)).getD n 0).2.re ≤ -a := by
      rw [hDn]
      have e : (-(B : ℤ) • tau 𝕜).2.re = -((B : ℝ) / dd 𝕜) := by
        have e0 : (-(B : ℤ) • tau 𝕜).2 = ((-((B : ℝ) / dd 𝕜) : ℝ) : ℂ) := by
          show (-(B : ℤ)) • (1 / (dd 𝕜 : ℂ)) = _
          rw [zsmul_eq_mul]; push_cast; ring
        rw [e0, Complex.ofReal_re]
      rw [Prod.snd_add, Complex.add_re, e]
      have : (A : ℝ) / dd 𝕜 ≤ (B : ℝ) / dd 𝕜 := div_le_div_of_nonneg_right (by exact_mod_cast hB) (Nat.cast_nonneg _)
      linarith
    have := hGd _ h1 h2 f hf b hb x
    rwa [hlM] at this
  induction A', hA' using Nat.le_induction with
  | base => rfl
  | succ B hB ih =>
    rw [← ih]
    have hmem := ((hsit 𝕜 n (c0 c) ι w k p hS M B).1 f hf)
    have hl2 : sh1 (sh1 M n (-(B : ℤ) • tau 𝕜)) n (-tau 𝕜) = sh1 M n (-((B + 1 : ℕ) : ℤ) • tau 𝕜) := by
      rw [(hlst n M 0 0 (-(B : ℤ) • tau 𝕜) (-tau 𝕜)).2.2.2.2.2.1]
      congr 1
      push_cast
      module
    have := hstep 𝕜 μ n c ι w k p (sh1 M n (-(B : ℤ) • tau 𝕜)) (l M) hSD hS (by rw [hIIn]; exact hC) (by rw [hIIn]; exact hT) (hDc B hB)
      (by rw [hl2]; exact hDc (B + 1) (Nat.le_succ_of_le hB)) _ hmem
    rw [hl2] at this
    exact this

end GeneralLinearForms.Proofs₂.ShiftOperatorStability
