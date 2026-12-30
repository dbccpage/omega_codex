import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma realDegree_pos₇ (𝕜 : Type) [RCLike 𝕜] : 0 < (dd 𝕜 : ℝ) := by
  have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
  exact_mod_cast this

theorem main : ExponentListShiftRules → JacquetFunctionalDecay → LoweringOperatorIterate → FirstRowIntegralExplicitBound → ExtendedFunctionalBounded := by
  intro hlst hJb hsit hJc2 𝕜 _ _ _ μ n c ι _ w k p l l' hSD hc hS hl hX L R
  obtain ⟨N₀, C₀, a₀, hG⟩ := hJb 𝕜 μ n c l hl L R (DegreeMulRankAddOne 𝕜 n)
  have hGd : Gd l L R a₀ := ⟨N₀, C₀, hG⟩
  set A : ℕ := ⌈((L.getD n 0).2.re + R + a₀) * dd 𝕜⌉₊ with hA
  have hA1 : (L.getD n 0).2.re + R + a₀ ≤ (A : ℝ) / dd 𝕜 := by
    rw [le_div_iff₀ (realDegree_pos₇ 𝕜)]
    exact Nat.le_ceil _
  obtain ⟨C, N', hs⟩ := (hsit 𝕜 n (c0 c) ι w k p hS L A).2.2.1 R N₀
  refine ⟨N', C₀ * C * ∫ x : Fin n → 𝕜, nx x ^ (-DegreeMulRankAddOne 𝕜 n) ∂Measure.pi fun _ => μ, fun z hz f hf B hB => ?_⟩
  set M := auxiliaryItem₄ L z with hM
  have hget := (hlst (n + 1) L z 0 0 0).2.1
  have hzi : ∀ i, ‖z i‖ ≤ R := fun i => (norm_le_pi_norm z i).trans hz
  have hNr1 : IsNearExponentList (n + 1) L R M := by
    intro i hi
    have := hget ⟨i, hi⟩
    simp only at this
    rw [this]
    exact ⟨rfl, by simpa using hzi ⟨i, hi⟩⟩
  have hNr : IsNearExponentList n L R M := fun i hi => hNr1 i (Nat.lt_succ_of_lt hi)
  have hMn : (M.getD n 0).2.re ≤ (L.getD n 0).2.re + R := by
    have := hget (Fin.last n)
    simp only [Fin.val_last] at this
    rw [this]
    show ((L.getD n 0).2 + z (Fin.last n)).re ≤ _
    rw [Complex.add_re]
    have := (Complex.re_le_norm (z (Fin.last n))).trans (hzi (Fin.last n))
    linarith
  rw [hX.2 L R a₀ hGd M hNr A (by linarith) f hf]
  have hE : ∀ e : CharacterEntry, ∀ i < n, (sh1 M n e).getD i 0 = M.getD i 0 := fun e => (hlst n M 0 0 e 0).2.2.2.2.1
  have hDn : ∀ e : CharacterEntry, (sh1 M n e).getD n 0 = M.getD n 0 + e := fun e => (hlst n M 0 0 e 0).2.2.2.1
  have hlM : ∀ e : CharacterEntry, l (sh1 M n e) = l M := by
    intro e
    rw [hl.nrm (sh1 M n e), hl.nrm M, (hlst n M 0 0 e 0).2.2.1]
  have hmem := (hsit 𝕜 n (c0 c) ι w k p hS M A).1 f hf
  have hdec : ∀ g ∈ NormalisedPrincipalSeries (n := n + 1) (sh1 M n (-(A : ℤ) • tau 𝕜)), ∀ b, PBk N₀ g b → ∀ x, ‖l M (JacquetFunctionals.res g x)‖ ≤ C₀ * b * nx x ^ (-DegreeMulRankAddOne 𝕜 n) := by
    intro g hg b hb x
    have h1 : IsNearExponentList n L R (sh1 M n (-(A : ℤ) • tau 𝕜)) := fun i hi => by rw [hE _ i hi]; exact hNr i hi
    have h2 : ((sh1 M n (-(A : ℤ) • tau 𝕜)).getD n 0).2.re ≤ -a₀ := by
      rw [hDn]
      have e : (-(A : ℤ) • tau 𝕜).2.re = -((A : ℝ) / dd 𝕜) := by
        have e0 : (-(A : ℤ) • tau 𝕜).2 = ((-((A : ℝ) / dd 𝕜) : ℝ) : ℂ) := by
          show (-(A : ℤ)) • (1 / (dd 𝕜 : ℂ)) = _
          rw [zsmul_eq_mul]; push_cast; ring
        rw [e0, Complex.ofReal_re]
      rw [Prod.snd_add, Complex.add_re, e]
      linarith
    have := hG _ h1 h2 g hg b hb x
    rwa [hlM] at this
  have := hJc2 𝕜 μ n c (sh1 M n (-(A : ℤ) • tau 𝕜)) (l M) N₀ C₀ hSD hdec _ hmem (C * B) (hs M hNr1 f hf B hB)
  calc ‖LoweredFirstRowIntegral μ c l w k p M A f‖ ≤ C₀ * (C * B) * ∫ x : Fin n → 𝕜, nx x ^ (-DegreeMulRankAddOne 𝕜 n) ∂Measure.pi fun _ => μ := this
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.JacquetFunctionalContinuity
