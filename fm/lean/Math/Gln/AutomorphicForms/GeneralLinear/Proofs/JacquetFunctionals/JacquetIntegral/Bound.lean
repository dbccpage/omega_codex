import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.ExponentLoweringOperator

open Filter Complex Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralBound₂
open GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

lemma nonneg_of_PBk {𝕜 : Type} [RCLike 𝕜] {n N : ℕ} {f : GL (Fin n) 𝕜 → ℂ} {B : ℝ} (h : PBk N f B) : 0 ≤ B :=
  (norm_nonneg _).trans (h [] (Nat.zero_le _) 1 (by simp [IsUnitaryGL]))

lemma one_le_normWeight {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (x : Fin n → 𝕜) : 1 ≤ nx x := by
  unfold nx
  have : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem main : ExponentListShiftRules → St_res → RestrictionDecayBound → JacquetFunctionalDecay := by
  intro hl hres hb 𝕜 _ _ _ μ n c l hlam L R K
  obtain ⟨N, C1, h1⟩ := hlam.cts L (max R 0)
  obtain ⟨C2, r, h2⟩ := hb 𝕜 n L R N
  have hd : 0 < (dd 𝕜 : ℝ) := by
    have : 0 < dd 𝕜 := Module.finrank_pos
    exact_mod_cast this
  refine ⟨N, |C1| * |C2|, (r + K) * 2 / dd 𝕜, fun M hM ha f hf B hB x => ?_⟩
  set z : Fin n → ℂ := fun i => (M.getD i 0).2 - (L.getD i 0).2 with hz
  have hzn : ‖z‖ ≤ max R 0 :=
    (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun i => ((hM i i.2).2).trans (le_max_left _ _)
  have hsh : auxiliaryItem₄ L z = auxiliaryItem₄ M (0 : Fin n → ℂ) := by
    unfold auxiliaryItem₄
    congr 1
    funext i
    rw [(hM i i.2).1]
    simp [hz]
  have hII : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (auxiliaryItem₄ M (0 : Fin n → ℂ)) = NormalisedPrincipalSeries M := by
    refine (hl n M 0 0 0 0).2.2.2.2.2.2 𝕜 _ fun i hi => ?_
    have := (hl n M 0 0 0 0).2.1 ⟨i, hi⟩
    simpa using this
  have hmem : res f x ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (auxiliaryItem₄ L z) := by
    rw [hsh, hII]; exact (hres 𝕜 n M x).1 f hf
  have hP := h2 M hM f hf B hB x
  have h3 := h1 z hzn (res f x) hmem _ hP
  rw [hsh, ← hlam.nrm M] at h3
  have hB0 := nonneg_of_PBk hB
  have hP0 := nonneg_of_PBk hP
  have hx := one_le_normWeight x
  have hexp : r + dd 𝕜 / 2 * (M.getD n 0).2.re ≤ -K := by
    have : (dd 𝕜 : ℝ) / 2 * (M.getD n 0).2.re ≤ dd 𝕜 / 2 * (-((r + K) * 2 / dd 𝕜)) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    have e : (dd 𝕜 : ℝ) / 2 * (-((r + K) * 2 / dd 𝕜)) = -(r + K) := by field_simp
    linarith
  have hpw : nx x ^ (r + dd 𝕜 / 2 * (M.getD n 0).2.re) ≤ nx x ^ (-K) :=
    Real.rpow_le_rpow_of_exponent_le hx hexp
  have hp0 : 0 ≤ nx x ^ (r + dd 𝕜 / 2 * (M.getD n 0).2.re) := Real.rpow_nonneg (by linarith) _
  calc ‖l M (res f x)‖ ≤ C1 * (C2 * B * nx x ^ (r + dd 𝕜 / 2 * (M.getD n 0).2.re)) := h3
    _ ≤ |C1| * (C2 * B * nx x ^ (r + dd 𝕜 / 2 * (M.getD n 0).2.re)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hP0
    _ ≤ |C1| * (|C2| * B * nx x ^ (-K)) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hB0) hpw hp0
          (mul_nonneg (abs_nonneg _) hB0)
    _ = |C1| * |C2| * B * nx x ^ (-K) := by ring

end GeneralLinearForms.Proofs₂.JacquetIntegralBound₂
