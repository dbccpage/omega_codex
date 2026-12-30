import Gln.Functoriality.SmallRank.RealGroups.Symplectic.HarishChandraXi
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
open Matrix Finset MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraAdmissibility
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {n : ℕ}
theorem gram_le (j : Fin n) {k : Sp n ℝ} (hk : k ∈ Kre n) {H : Fin n → ℝ} (h : AutomorphicComparison.InPositiveChamber H) :
    WhittakerFunctionals.gram j (k * dgR H) ≤ Real.exp (2 * ∑ i ∈ Iic j, H i) := by
  have hQ : lowerRowsUpTo j k * (lowerRowsUpTo j k)ᵀ = 1 := by
    rw [lowerRowsUpTo, transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, mem_Kre.1 hk,
      submatrix_one _ (fun a b h => Subtype.ext (Sum.inr_injective h))]
  rw [WhittakerFunctionals.gram, lowerRowsUpTo_mul, WhittakerFunctionals.realDiagonalSp_val, transpose_mul, diagonal_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc (lowerRowsUpTo j k),
    diagonal_mul_diagonal]
  refine det_compress hQ hQ (Real.exp_pos _).le fun f hf => ?_
  simp only [← Real.exp_add]
  rw [← Real.exp_sum, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, sum_add_distrib, ← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  have h0 := h.2 j
  calc ∑ i, wtL H (f i) ≤ ∑ i, (max (wtL H (f i) - H j) 0 + H j) := sum_le_sum fun i _ => by
        have := le_max_left (wtL H (f i) - H j) 0; linarith
    _ = ∑ a ∈ univ.map ⟨f, hf⟩, max (wtL H a - H j) 0 + (Iic j).card * H j := by
        have : (univ.filter fun x => x ≤ j) = Iic j := by ext; simp
        simp [sum_add_distrib, Fintype.card_subtype, this]
    _ ≤ ∑ a, max (wtL H a - H j) 0 + (Iic j).card * H j :=
        add_le_add_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _) _
    _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [wtL, Sum.elim_inl, Sum.elim_inr]
        rw [sum_eq_zero (f := fun i => max (-H i - H j) 0) fun i _ => max_eq_right (by linarith [h.2 i]), add_zero,
          ← sum_subset (subset_univ (Iic j)) fun i _ hi => max_eq_right (sub_nonpos.2 (h.1 (le_of_not_ge (by simpa using hi)))),
          sum_congr rfl fun i hi => max_eq_left (sub_nonneg.2 (h.1 (mem_Iic.1 hi)))]
        simp
theorem dhalf_low {k : Sp n ℝ} (hk : k ∈ Kre n) {H : Fin n → ℝ} (h : AutomorphicComparison.InPositiveChamber H) :
    Real.exp (-AutomorphicComparison.weylVectorEval H) ≤ dhalf (k * dgR H) := by
  have e : AutomorphicComparison.weylVectorEval H = ∑ j, ∑ i ∈ Iic j, H i := by
    rw [sum_comm' (t' := univ) (s' := fun i => Ici i) (by simp), AutomorphicComparison.weylVectorEval]
    refine sum_congr rfl fun i _ => ?_
    simp [Nat.cast_sub i.2.le]
  rw [e, dhalf_eq, ← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun j _ => ?_
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos (gram_pos _ _) (gram_le j hk h) (by norm_num))
  rw [← Real.exp_mul]; congr 1; ring
theorem xiLow (n : ℕ) : AutomorphicComparison.XiLow n := ⟨1, one_pos, fun H h => by
  have := integral_mono (μ := normalizedHaar (Kre n) Set.univ) (integrable_const (Real.exp (-AutomorphicComparison.weylVectorEval H)))
    ((dhalf_cont.comp (continuous_subtype_val.mul (continuous_const (y := dgR H)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)) fun k => dhalf_low k.2 h
  simpa [HarishChandraXi] using this⟩
end LocalHarmonicAnalysis.HarishChandraAdmissibility
