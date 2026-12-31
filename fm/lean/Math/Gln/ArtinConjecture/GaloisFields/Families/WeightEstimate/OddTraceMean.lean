import Gln.ArtinConjecture.GaloisFields.Parts.Part10
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW

instance grpBorel (n : ℕ) (sp : Prop) : BorelSpace (grp n sp) := ⟨rfl⟩

theorem int_mul_left (n : ℕ) (sp : Prop) (μ : Measure (grp n sp)) [μ.IsMulLeftInvariant] (c : grp n sp)
    (f : grp n sp → ℂ) : ∫ g, f (c * g) ∂μ = ∫ g, f g ∂μ :=
  integral_mul_left_eq_self f c


theorem grp_val_cont (n : ℕ) (sp : Prop) :
    Continuous fun g : grp n sp => (g.val.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :=
  Continuous.comp (continuous_subtype_val (p := fun M => M ∈ ArtinGalois.AW.OddUnitaryGroup n)) continuous_subtype_val

theorem tr_pow_cont (n : ℕ) (sp : Prop) (m : ℕ) :
    Continuous fun g : grp n sp => ((g.val.val ^ m : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).trace :=
  Continuous.matrix_trace (Continuous.pow (f := fun g : grp n sp => g.val.val) (grp_val_cont n sp) m)

theorem tr_pow_bound (n : ℕ) (sp : Prop) (m : ℕ) (g : grp n sp) :
    ‖((g.val.val ^ m : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).trace‖ ≤ 2 * n + 1 := by
  have hU : g.val.val ^ m ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := pow_mem g.val.2 m
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖Matrix.diag (g.val.val ^ m) i‖ ≤ ∑ _i : Fin (2 * n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hU i i
    _ = 2 * n + 1 := by simp

theorem tr_pow_int (n : ℕ) (sp : Prop) (m : ℕ) (μ : Measure (grp n sp)) [IsFiniteMeasure μ] :
    Integrable (fun g : grp n sp => ((g.val.val ^ m : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).trace) μ :=
  Integrable.of_bound (tr_pow_cont n sp m).aestronglyMeasurable (2 * n + 1) (ae_of_all _ (tr_pow_bound n sp m))

theorem integral_trace_pow_eq_zero (n : ℕ) (sp : Prop) (hsp : sp) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m < 2 * n + 1)
    (μ : Measure (grp n sp)) [μ.IsMulLeftInvariant] :
    ∫ g, ((g.val.val ^ m : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).trace ∂μ = 0 := by
  set N := 2 * n + 1 with hN
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hω
  have hprim : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N (by omega)
  have hω1 : ‖ω‖ = 1 := hprim.norm'_eq_one (by omega)
  set M : Matrix (Fin N) (Fin N) ℂ := ω • (1 : Matrix (Fin N) (Fin N) ℂ) with hM
  have hU : M ∈ ArtinGalois.AW.OddUnitaryGroup n := by
    rw [Matrix.mem_unitaryGroup_iff, hM, star_smul, star_one, smul_mul_smul_comm, one_mul]
    have : ω * star ω = 1 := by
      rw [show star ω = conj ω from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω1]; norm_num
    rw [this, one_smul]
  have hG : (⟨M, hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ grp n sp := by
    show if sp then _ else _
    rw [if_pos hsp]
    show M.det = 1
    rw [hM, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact hprim.pow_eq_one
  set c : grp n sp := ⟨⟨M, hU⟩, hG⟩ with hc
  have hinv := int_mul_left n sp μ c (fun g => ((g.val.val ^ m : Matrix (Fin N) (Fin N) ℂ)).trace)
  have hcg : ∀ g : grp n sp, (((c * g).val.val ^ m : Matrix (Fin N) (Fin N) ℂ)).trace =
      ω ^ m * ((g.val.val ^ m : Matrix (Fin N) (Fin N) ℂ)).trace := fun g => by
    show ((M * g.val.val) ^ m).trace = _
    rw [hM, Matrix.smul_mul, one_mul, smul_pow, Matrix.trace_smul, smul_eq_mul]
  simp only [hcg] at hinv
  rw [integral_const_mul] at hinv
  have hne : ω ^ m ≠ 1 := hprim.pow_ne_one_of_pos_of_lt (by omega) hmN
  have h0 : (ω ^ m - 1) * ∫ g, ((g.val.val ^ m : Matrix (Fin N) (Fin N) ℂ)).trace ∂μ = 0 := by
    rw [sub_mul, hinv, one_mul, sub_self]
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd (sub_eq_zero.1 h) hne
  · exact h


def signDiagonal (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ := Matrix.diagonal fun i => if i = 0 then 1 else -1

theorem grp_apply_col_zero (n : ℕ) (sp : Prop) (hsp : ¬ sp) (g : grp n sp) (i : Fin (2 * n + 1)) :
    g.val.val i 0 = if i = 0 then 1 else 0 := by
  have h := g.2
  change (if sp then _ else _) at h
  rw [if_neg hsp] at h
  have := congrFun h.2 i
  rw [Matrix.mulVec_single_one] at this
  simp only [Pi.single_apply] at this
  exact this

theorem grp_apply_row_zero (n : ℕ) (sp : Prop) (hsp : ¬ sp) (g : grp n sp) (j : Fin (2 * n + 1)) :
    g.val.val 0 j = if j = 0 then 1 else 0 := by
  have hu : star g.val.val * g.val.val = 1 := Matrix.mem_unitaryGroup_iff'.1 g.val.2
  have e := congrFun (congrFun hu j) 0
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [grp_apply_col_zero n sp hsp g, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.star_apply] at e
  have e2 : g.val.val 0 j = star (if j = 0 then (1 : ℂ) else 0) := by rw [← e, star_star]
  rw [e2]
  split_ifs <;> simp

theorem signDiagonal_comm (n : ℕ) (sp : Prop) (hsp : ¬ sp) (g : grp n sp) : signDiagonal n * g.val.val = g.val.val * signDiagonal n := by
  ext i j
  rw [signDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp [hi, hj]
  · rw [if_pos hi, if_neg hj, hi, grp_apply_row_zero n sp hsp g j, if_neg hj]; simp
  · rw [if_neg hi, if_pos hj, hj, grp_apply_col_zero n sp hsp g i, if_neg hi]; simp
  · rw [if_neg hi, if_neg hj]; ring

theorem signDiagonal_mul_self (n : ℕ) : signDiagonal n * signDiagonal n = 1 := by
  rw [signDiagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; split_ifs <;> norm_num

theorem signDiagonal_mem_grp (n : ℕ) (sp : Prop) (hsp : ¬ sp) :
    ∃ hU : signDiagonal n ∈ ArtinGalois.AW.OddUnitaryGroup n, (⟨signDiagonal n, hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ grp n sp := by
  have hstar : star (signDiagonal n) = signDiagonal n := by
    rw [signDiagonal, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1; funext i; by_cases h : i = 0 <;> simp [h]
  have hU : signDiagonal n ∈ ArtinGalois.AW.OddUnitaryGroup n := by
    rw [Matrix.mem_unitaryGroup_iff, hstar, signDiagonal_mul_self]
  refine ⟨hU, ?_⟩
  show if sp then _ else _
  rw [if_neg hsp]
  refine ⟨?_, ?_⟩
  · ext i j
    show ((signDiagonal n)ᵀ * DegenerateAlternatingMatrix n * signDiagonal n) i j = DegenerateAlternatingMatrix n i j
    rw [signDiagonal, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    unfold DegenerateAlternatingMatrix
    simp only [Matrix.of_apply]
    by_cases h : i.val + j.val = 2 * n + 1
    · have hi : i ≠ 0 := fun e => by rw [e] at h; have := j.isLt; simp at h; omega
      have hj : j ≠ 0 := fun e => by rw [e] at h; have := i.isLt; simp at h; omega
      rw [if_neg hi, if_neg hj]; ring
    · simp [h]
  · ext i
    show (signDiagonal n *ᵥ (Pi.single (0 : Fin (2 * n + 1)) (1 : ℂ) : Fin (2 * n + 1) → ℂ)) i =
      (Pi.single (0 : Fin (2 * n + 1)) (1 : ℂ) : Fin (2 * n + 1) → ℂ) i
    rw [signDiagonal, Matrix.mulVec_diagonal]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]


theorem signDiagonal_pow_odd (n m : ℕ) (hm : Odd m) : signDiagonal n ^ m = signDiagonal n := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_succ, pow_mul, sq, signDiagonal_mul_self, one_pow, one_mul]

theorem trace_signDiagonal_mul (n : ℕ) (sp : Prop) (hsp : ¬ sp) (h : grp n sp) :
    (signDiagonal n * h.val.val).trace = 2 - h.val.val.trace := by
  have h00 : h.val.val 0 0 = 1 := by rw [grp_apply_col_zero n sp hsp h 0, if_pos rfl]
  unfold Matrix.trace
  simp only [Matrix.diag, signDiagonal, Matrix.diagonal_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 * n + 1))),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 * n + 1)))]
  rw [if_pos rfl, h00, Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]]
  simp only [neg_one_mul, Finset.sum_neg_distrib]
  ring

theorem integral_trace_pow_eq_one_of_odd (n : ℕ) (sp : Prop) (hsp : ¬ sp) (m : ℕ) (hodd : Odd m) (μ : Measure (grp n sp))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∫ g, ((g.val.val ^ m : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).trace ∂μ = 1 := by
  obtain ⟨hU, hG⟩ := signDiagonal_mem_grp n sp hsp
  set c : grp n sp := ⟨⟨signDiagonal n, hU⟩, hG⟩ with hc
  have hinv := int_mul_left n sp μ c (fun g => ((g.val.val ^ m : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).trace)
  have hcg : ∀ g : grp n sp, (((c * g).val.val ^ m : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).trace =
      2 - ((g.val.val ^ m : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).trace := fun g => by
    show ((signDiagonal n * g.val.val) ^ m).trace = _
    rw [(Commute.mul_pow (signDiagonal_comm n sp hsp g) m), signDiagonal_pow_odd n m hodd]
    have e : (g ^ m).val.val = g.val.val ^ m := by simp
    rw [← e, trace_signDiagonal_mul n sp hsp (g ^ m)]
  simp only [hcg] at hinv
  rw [integral_sub (integrable_const _) (tr_pow_int n sp m μ), integral_const] at hinv
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hinv
  linear_combination (-1 / 2 : ℂ) * hinv

end ArtinGaloisProofs.TraceWeightEstimate
