import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.WhittakerFunctions.TorusBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetWhittakerGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem entryBound_mul_succ {o g : GL (Fin n) 𝕜} {C : ℝ} (ho : HasEntriesBoundedBy 1 o) (hg : HasEntriesBoundedBy C g) (hC : 0 ≤ C) : HasEntriesBoundedBy ((n + 1) * C) (o * g) := by
  have hle : (n : ℝ) * C ≤ (n + 1) * C := by nlinarith
  intro a b
  constructor
  · rw [Units.val_mul, Matrix.mul_apply]
    refine ((norm_sum_le _ _).trans ?_).trans hle
    calc ∑ k, ‖o.val a k * g.val k b‖ ≤ ∑ _k : Fin n, C := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; calc _ ≤ 1 * C := mul_le_mul (ho a k).1 (hg k b).1 (norm_nonneg _) zero_le_one
            _ = C := one_mul C
      _ = n * C := by simp
  · show ‖(g.inv * o.inv) a b‖ ≤ _
    rw [Matrix.mul_apply]
    refine ((norm_sum_le _ _).trans ?_).trans hle
    calc ∑ k, ‖g.inv a k * o.inv k b‖ ≤ ∑ _k : Fin n, C := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; calc _ ≤ C * 1 := mul_le_mul (hg a k).2 (ho k b).2 (norm_nonneg _) hC
            _ = C := mul_one C
      _ = n * C := by simp

theorem arith {C Bm X S Pr : ℝ} (q : ℝ) (r m : ℕ) (hC : 1 ≤ C) (hB : 0 ≤ Bm) (hS : 0 ≤ S) (hq : 0 ≤ q) :
    (q * C) ^ r * (Bm * (1 + (1 + C ^ 2 * S)) ^ m + Pr * ((q * C) ^ 2 * X) ^ m * Bm) ≤
      (q ^ r * ((2 + S) ^ m + Pr * (q ^ 2 * X) ^ m)) * Bm * C ^ (r + 2 * m) := by
  have c2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have e2 : 1 + (1 + C ^ 2 * S) ≤ C ^ 2 * (2 + S) := by nlinarith
  have e3 : (1 + (1 + C ^ 2 * S)) ^ m ≤ C ^ (2 * m) * (2 + S) ^ m := by
    rw [pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) e2 m
  have e4 : ((q * C) ^ 2 * X) ^ m = C ^ (2 * m) * (q ^ 2 * X) ^ m := by
    rw [pow_mul, ← mul_pow]; congr 1; ring
  rw [e4]
  calc (q * C) ^ r * (Bm * (1 + (1 + C ^ 2 * S)) ^ m + Pr * (C ^ (2 * m) * (q ^ 2 * X) ^ m) * Bm)
      ≤ (q * C) ^ r * (Bm * (C ^ (2 * m) * (2 + S) ^ m) + Pr * (C ^ (2 * m) * (q ^ 2 * X) ^ m) * Bm) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [mul_le_mul_of_nonneg_left e3 hB]
    _ = _ := by rw [mul_pow, pow_add]; ring

theorem main : InducedSpaceStability → St_k2 → SmoothNormPolynomialGrowth → SmoothNormTranslationLipschitz → ElementaryMatricesGenerateUnipotent → ExponentListShiftRules → WhittakerModerateGrowth₂ → WhittakerContinuousEquivariant → WhittakerGaugeEstimate₂ := by
  intro k1d k2 _ k4 _ lst wg0 wc 𝕜 _ _ _ μ n c hμ hc hlam L R
  obtain ⟨N0, r, A0, h0⟩ := wg0 𝕜 μ n c hμ hlam L R
  choose A4 δ hδ h4 using fun N => k4 𝕜 n L R N
  refine ⟨r, fun N => r + 2 * (N * n), fun N => N0 + N * n, fun N => |A0| * (((n : ℝ) + 1) ^ r * ((2 + ∑ k ∈ Finset.range (N * n), ((n : ℝ) + 1) ^ 2 * ‖x0 c‖ / δ (N0 + k)) ^ (N * n) +
    (∏ k ∈ Finset.range (N * n), |A4 (N0 + k)|) * (((n : ℝ) + 1) ^ 2 * ‖x0 c‖) ^ (N * n))), ?_⟩
  intro z hz f hf B hB g C hC hg N y t o hy ho
  have hNr : IsNearExponentList n L R (auxiliaryItem₄ L z) := by
    intro i hi
    rw [(lst n L z 0 0 0).2.1 ⟨i, hi⟩]
    refine ⟨rfl, ?_⟩
    simp only [add_sub_cancel_left]
    exact (norm_le_pi_norm z ⟨i, hi⟩).trans hz
  have C0 : 0 ≤ C := by linarith
  have og : HasEntriesBoundedBy (((n : ℝ) + 1) * C) (o * g) := entryBound_mul_succ ((k2 𝕜 n).2.1 o o ho ho).1 hg C0
  have hC1 : 1 ≤ ((n : ℝ) + 1) * C := one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hC
  have hb := bound k1d hc hf (hlam.typ (auxiliaryItem₄ L z)) (N0 := N0) (r := r) (A0 := |A0|)
    (fun G hG B hB g C hC hg => (h0 z hz G hG B hB g C hC hg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (derivBound_constant_nonneg hB)) (by positivity)))
    (fun N => |A4 N|) δ
    (fun N => ⟨hδ N, fun f hf B y ε h1 h2 h3 h5 => PBk_mono_bound (h4 N _ hNr f hf B y ε h1 h2 h3 h5)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) h1) (derivBound_constant_nonneg h5))⟩)
    (abs_nonneg _) (fun N => abs_nonneg _) N hC1 (hB N) t (o * g) og
  have e1 : y * dg t * o * g = y * (dg t * (o * g)) := by group
  have e2 : ∑ k ∈ Finset.range (N * n), (((n : ℝ) + 1) * C) ^ 2 * ‖x0 c‖ / δ (N0 + k) = C ^ 2 * ∑ k ∈ Finset.range (N * n), ((n : ℝ) + 1) ^ 2 * ‖x0 c‖ / δ (N0 + k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  show ‖Wf μ c (auxiliaryItem₄ L z) f (y * dg t * o * g)‖ * _ ≤ _
  rw [e1, (wc 𝕜 μ n c hμ hlam _ f hf).2 y _ hy, norm_mul, additiveCharacter_norm, one_mul, ← Finset.prod_filter]
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith [one_le_torusHeight₂ t]) r))
  rw [e2]
  have ar := arith (X := ‖x0 c‖) (S := ∑ k ∈ Finset.range (N * n), ((n : ℝ) + 1) ^ 2 * ‖x0 c‖ / δ (N0 + k)) (Pr := ∏ k ∈ Finset.range (N * n), |A4 (N0 + k)|) ((n : ℝ) + 1) r (N * n) hC (derivBound_constant_nonneg (hB N))
    (Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (hδ (N0 + k)).le) (by positivity)
  beta_reduce
  calc _ ≤ |A0| * _ := mul_le_mul_of_nonneg_left ar (abs_nonneg _)
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.JacquetWhittakerGrowth
