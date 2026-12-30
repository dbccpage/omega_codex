import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma cc_ne (v : 𝕜) (hv : v ≠ 0) : cc v ≠ 0 := by
  intro h1
  unfold cc at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  exact hv (RCLike.ext (by simpa using hre) (by simpa using him))

theorem main : St_alg → ExistsExtendedJacquetFamily → ExtendedFunctionalBounded → ExtendedFunctionalEntire → ExtendedFunctionalWhittakerType → ExtendedFunctionalEqJacquetIntegral → ExistsJacquetFamilyRankZero → ArchimedeanWhittaker.St_lam := by
  intro halg hC hcts hhol htyp hint h0 𝕜 _ _ _ μ n c hSD hc
  have hex : ∀ n : ℕ, ∃ l, IsLam (n := n) μ c l := by
    intro n
    induction n with
    | zero => exact h0 𝕜 μ c hSD
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      have hγ : c0 c ≠ 0 := by
        unfold c0
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (cc_ne c hc)
      obtain ⟨ι, _, w, k, p, hS⟩ := halg 𝕜 n (c0 c) hγ
      obtain ⟨l', hX⟩ := hC 𝕜 μ n c ι w k p l hSD hc hS hl
      exact ⟨l', ⟨hX.1, hcts 𝕜 μ n c ι w k p l l' hSD hc hS hl hX, htyp 𝕜 μ n c ι w k p l l' hSD hc hS hl hX,
        hhol 𝕜 μ n c ι w k p l l' hSD hc hS hl hX, hint 𝕜 μ n c ι w k p l l' hSD hc hS hl hX⟩⟩
  unfold lam
  rw [dif_pos (hex n)]
  exact (hex n).choose_spec

end GeneralLinearForms.Proofs₂.JacquetFunctionalExistence
