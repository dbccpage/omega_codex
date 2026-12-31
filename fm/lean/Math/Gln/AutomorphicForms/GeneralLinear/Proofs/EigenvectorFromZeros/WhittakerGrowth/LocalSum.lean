import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.LocalAdditiveCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.UnramifiedValues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerGrowthAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.ShintaniRecursionProof (adj un unipotent_mem_integralGL_of_valuation_le v_zpow_le sup_single diagonal_conj_apply₅ whittaker_diagonal_mul_unipotent)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n J : ℕ}

theorem whittaker_eq_zero_of_not_antitone (ψ : AddChar (v.adicCompletion k) ℂ) (W : GL (Fin n) (v.adicCompletion k) → ℂ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    (hψ : ∃ x ∈ v.adicCompletionIntegers k, ψ (x / ϖ) ≠ 1)
    (hW : ∀ y g, Uni y → W (y * g) = ψ (sup 0 y) * W g) (hK : ∀ x ∈ KO v n, Uni x → ∀ g, W (g * x) = W g)
    (l : Fin n → ℤ) (h : ¬ Antitone l) : W (dg fun j => ϖ ^ l j) = 0 := by
  obtain ⟨i, i', hii, hl⟩ := adj h
  obtain ⟨x, hx, hx1⟩ := hψ
  have hne : i' ≠ i := fun e => by rw [e] at hii; omega
  set c : v.adicCompletion k := x * (ϖ ^ (l i' - l i - 1)).val with hc
  have hcv : Valued.v c ≤ 1 := by
    rw [hc, map_mul]
    exact mul_le_one' hx (v_zpow_le hϖ (by omega))
  have hNN : Matrix.single i i' c * Matrix.single i i' c = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hne _
  set u := un (Matrix.single i i' c) hNN with hu
  have huv : ∀ a b, u.val a b = (1 : Matrix _ _ (v.adicCompletion k)) a b + Matrix.single i i' c a b := fun a b => rfl
  have huK : u ∈ KO v n := unipotent_mem_integralGL_of_valuation_le _ fun a b => by
    rw [Matrix.single_apply]; split_ifs
    · exact hcv
    · simp
  have huU : Uni u := by
    intro a b hab
    rw [huv, Matrix.single_apply, if_neg, add_zero, Matrix.one_apply]
    rintro ⟨rfl, rfl⟩
    have : i'.val ≤ i.val := hab
    omega
  have e0 : (ϖ ^ l i * (ϖ ^ l i')⁻¹ * ϖ ^ (l i' - l i - 1) : (v.adicCompletion k)ˣ) = ϖ⁻¹ := by
    rw [← _root_.zpow_neg, ← _root_.zpow_add, ← _root_.zpow_add, ← _root_.zpow_neg_one]
    congr 1
    ring
  have e1 : sup 0 (dg (fun j => ϖ ^ l j) * u * (dg fun j => ϖ ^ l j)⁻¹) = x / ϖ := by
    rw [sup_single _ i i' hii, diagonal_conj_apply₅, huv, Matrix.one_apply, if_neg hne.symm, zero_add, Matrix.single_apply,
      if_pos ⟨rfl, rfl⟩, div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← e0, hc]
    · push_cast; ring
    · intro a b hab ha
      have hab' : a ≠ b := fun e => by rw [e] at hab; omega
      rw [diagonal_conj_apply₅, huv, Matrix.one_apply, if_neg hab', Matrix.single_apply, if_neg (fun e => ha e.1.symm), add_zero, mul_zero]
  have e2 := whittaker_diagonal_mul_unipotent ψ W hW (fun j => ϖ ^ l j) huU 1
  rw [mul_one, mul_one, hK u huK huU, e1] at e2
  by_contra h0
  exact hx1 (mul_right_cancel₀ h0 (by rw [one_mul]; exact e2.symm))

theorem anti_pad (l : Fin J → ℤ) (h : Antitone (padWithZeros (J + 1) l)) : Antitone l ∧ 0 ≤ l := by
  have p1 : ∀ a : Fin J, padWithZeros (J + 1) l a.castSucc = l a := fun a => by simp [padWithZeros]
  have p2 : padWithZeros (J + 1) l (Fin.last J) = 0 := by simp [padWithZeros]
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · rw [← p1 a, ← p1 b]; exact h (Fin.castSucc_le_castSucc_iff.2 hab)
  · show 0 ≤ l a
    rw [← p1 a, ← p2]; exact h (Fin.le_last _)

variable (ψ : AddChar (v.adicCompletion k) ℂ) (w : GL (Fin (J + 1)) (v.adicCompletion k) → ℂ)

theorem whittaker_eq_zero_of_not_antitone_nonneg {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (hψ : ∃ x ∈ v.adicCompletionIntegers k, ψ (x / ϖ) ≠ 1)
    (hW : ∀ y g, Uni y → w (y * g) = ψ (sup 0 y) * w g) (hP : ∀ x ∈ KO v (J + 1), IsUnipotentFromRow J x → ∀ g, w (g * x) = w g)
    (l : Fin J → ℤ) (h : ¬ (Antitone l ∧ 0 ≤ l)) : w (up J.le_succ (dg fun j => ϖ ^ l j)) = 0 := by
  rw [GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors.upperBlock_diagonalGL_zpow]
  exact whittaker_eq_zero_of_not_antitone ψ w hϖ hψ hW (fun x hx hu => hP x hx fun a b _ hab => hu a b hab) _ fun h' => h (anti_pad l h')

theorem card_res (v : Pl k) : (Nat.card (Fin J → 𝓞 k ⧸ v.asIdeal) : ℂ) = (q v : ℂ) ^ J := by
  rw [Nat.card_fun, Nat.card_fin, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  simp [q]

theorem locS (K : AdelicBasicFacts) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (hψ1 : ∀ x ∈ v.adicCompletionIntegers k, ψ x = 1)
    (hW : ∀ y g, Uni y → w (y * g) = ψ (sup 0 y) * w g) (hP : ∀ x ∈ KO v (J + 1), IsUnipotentFromRow J x → ∀ g, w (g * x) = w g)
    (i : ℕ) (hi : i ≤ J) (l : Fin J → ℤ) (hl : Antitone l) (h0 : 0 ≤ l) :
    ∑ᶠ c : Fin J → 𝓞 k ⧸ v.asIdeal, ∑ᶠ h ∈ MulAction.orbit (KO v J) ((blockScalarDiagonal i ϖ : GL (Fin J) _) : _ ⧸ KO v J),
      w (up J.le_succ (dg fun j => ϖ ^ l j) * (col J (lf v c) * up J.le_succ h.out)) =
    (q v : ℂ) ^ J * ∑ I ∈ Finset.powersetCard i Finset.univ, ((q v : ℝ) : ℂ) ^ GeneralLinearForms.Proofs₂.HeckeWhittakerAction.CosetExponent I *
      w (up J.le_succ (GeneralLinearForms.Proofs₂.HeckeWhittakerAction.T ϖ (l + GeneralLinearForms.Proofs₂.HeckeWhittakerAction.one I))) := by
  have A := K.mat (v.adicCompletion k) (J + 1)
  have A' := K.mat (v.adicCompletion k) J
  have h1 := GeneralLinearForms.Proofs₂.HeckeWhittakerAction.hk1 ψ (fun h => w (up J.le_succ h)) K.cos hϖ hψ1
    (fun y g hy => by
      show w (up J.le_succ (y * g)) = _
      rw [map_mul, hW _ _ ((A.z0 _).2.1.2 ((A.up J J.le_succ y).2.2.1 0 ((A'.z0 _).2.1.1 hy))), (A.up J J.le_succ y).2.2.2.1])
    (fun x hx g => by
      show w (up J.le_succ (g * x)) = _
      rw [map_mul, hP _ (GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact v x hx) (((A.up J J.le_succ x).2.1 J le_rfl).2 (A'.z0 x).2.2.2.2.1)])
    i hi l hl
  have h2 : ∀ (c : Fin J → 𝓞 k ⧸ v.asIdeal) (h : GL (Fin J) (v.adicCompletion k)),
      w (up J.le_succ (dg fun j => ϖ ^ l j) * (col J (lf v c) * up J.le_succ h)) = w (up J.le_succ ((dg fun j => ϖ ^ l j) * h)) := by
    intro c h
    rw [← mul_assoc, (A.cj J J.le_succ _ _).1, mul_assoc, hW _ _ (A.col J _ 0).1.1, ← map_mul, hψ1, one_mul]
    rw [(A.col J _ 0).2.2]
    split_ifs
    · unfold lastEntry
      refine Subring.sum_mem _ fun a _ => ?_
      split_ifs
      · show ((diagonal fun i => ((ϖ ^ l i : (v.adicCompletion k)ˣ) : v.adicCompletion k)) *ᵥ lf v c) a ∈ _
        rw [Matrix.mulVec_diagonal]
        exact mul_mem (v_zpow_le hϖ (h0 a)) (HeightOneSpectrum.coe_mem_adicCompletionIntegers _ _)
      · exact zero_mem _
    · exact zero_mem _
  simp only [h2]
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have := Fintype.ofFinite (Fin J → 𝓞 k ⧸ v.asIdeal)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, card_res]
  congr 1

end GeneralLinearForms.Proofs₂.WhittakerGrowthAction
