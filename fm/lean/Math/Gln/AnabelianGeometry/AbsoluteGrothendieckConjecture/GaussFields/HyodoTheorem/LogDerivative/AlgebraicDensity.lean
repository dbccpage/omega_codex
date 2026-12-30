import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.NewtonMethod

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]
  [IsUltrametricDist CC]

theorem isAlgebraicOverSubfield_pow {K : Subfield CC} {a : CC} (ha : isAlgebraicOverSubfield K a) (n : ℕ) :
    isAlgebraicOverSubfield K (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isAlgebraicOverSubfield_of_mem K.one_mem
  | succ n ih => rw [pow_succ]; exact isAlgebraicOverSubfield_mul ih ha

theorem isAlgebraicOverSubfield_sum {K : Subfield CC} {ι : Type*} (s : Finset ι) (f : ι → CC)
    (hf : ∀ i ∈ s, isAlgebraicOverSubfield K (f i)) : isAlgebraicOverSubfield K (∑ i ∈ s, f i) :=
  Finset.sum_induction f (isAlgebraicOverSubfield K) (fun _ _ ha hb => isAlgebraicOverSubfield_add ha hb)
    (isAlgebraicOverSubfield_of_mem K.zero_mem) hf

theorem norm_eval_le_of_small_coeffs (d : ℕ) (δ : ℕ → CC) {η : ℝ} (hη : 0 ≤ η) (hδ : ∀ i, ‖δ i‖ ≤ η)
    {z : CC} (hz : ‖z‖ ≤ 1) :
    ‖(∑ i ∈ Finset.range d, Polynomial.C (δ i) * Polynomial.X ^ i).eval z‖ ≤ η ∧
      ‖(Polynomial.derivative
        (∑ i ∈ Finset.range d, Polynomial.C (δ i) * Polynomial.X ^ i)).eval z‖ ≤ η := by
  constructor
  · rw [Polynomial.eval_finsetSum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hη (fun i _ => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, norm_mul,
      norm_pow]
    exact (mul_le_mul (hδ i) (pow_le_one₀ (norm_nonneg _) hz) (by positivity) hη).trans
      (le_of_eq (mul_one η))
  · rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hη (fun i _ => ?_)
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_mul, norm_pow]
    have h1 : ‖(i : CC)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one CC i
    have h2 : ‖z‖ ^ (i - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    calc ‖δ i‖ * ‖(i : CC)‖ * ‖z‖ ^ (i - 1) ≤ η * 1 * 1 := by
          gcongr
          exact hδ i
      _ = η := by ring

theorem de_ne_zero_of_charZero [CharZero CC] (S : gaussFieldSetting p CC) : S.de ≠ 0 := by
  intro h0
  have hd : S.F.natDegree ≠ 0 := by
    intro hd
    have hc : S.F.coeff 0 = 1 := by
      have := S.F_monic.coeff_natDegree; rwa [hd] at this
    have h1 : S.F = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc, map_one]
    have := S.F_root
    rw [h1, Polynomial.eval_one] at this
    exact one_ne_zero this
  have hder0 : S.F.derivative ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff (S.F.natDegree - 1)) h
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at this
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hd), S.F_monic.coeff_natDegree, one_mul]
      at this
    have h2 : ((S.F.natDegree - 1 : ℕ) : CC) + 1 = (S.F.natDegree : CC) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd)]; push_cast; ring
    rw [h2] at this
    exact hd (by exact_mod_cast this)
  have hmin := S.F_min S.F.derivative hder0
    (derivative_coeff_mem_subfield S.FF0 S.F (fun n => (S.F_coeff n).1)) h0
  exact absurd hmin (not_le.2 (Polynomial.natDegree_derivative_lt hd))

theorem gaussFieldSetting_norm_de_le_one (S : gaussFieldSetting p CC) : ‖S.de‖ ≤ 1 :=
  (taylor_remainder_unitBall_poly S.F (fun n => (S.F_coeff n).2) (norm_x_le_one S)
    (by simp : ‖(0 : CC)‖ ≤ 1)).2.2.2

variable [CompleteSpace CC] [CharZero CC]

theorem exists_algebraic_near_generator (S : gaussFieldSetting p CC) {η : ℝ} (hη0 : 0 < η) (hηd : η < ‖S.de‖ ^ 2) :
    ∃ x₁ ∈ S.FF, isAlgebraicOverSubfield (gaussRationalFunctionField S) x₁ ∧ ‖x₁ - S.x‖ ≤ η / ‖S.de‖ := by
  have hde1 := gaussFieldSetting_norm_de_le_one S
  have hde0 : 0 < ‖S.de‖ := norm_pos_iff.2 (de_ne_zero_of_charZero S)
  have hη1 : η ≤ 1 := hηd.le.trans (pow_le_one₀ hde0.le hde1)
  have hηde : η < ‖S.de‖ := hηd.trans_le (by nlinarith)
  have happ : ∀ i, ∃ c' ∈ gaussRationalFunctionField S, ‖S.F.coeff i - c'‖ < η := by
    intro i
    have hi : S.F.coeff i ∈ closure ((gaussRationalFunctionField S : Set CC)) := by
      have := (S.F_coeff i).1
      rw [← SetLike.mem_coe, S.FF0_eq] at this
      exact this
    obtain ⟨c', hc', hdist⟩ := Metric.mem_closure_iff.1 hi η hη0
    exact ⟨c', hc', by rwa [dist_eq_norm] at hdist⟩
  choose c' hc'Cy hc'n using happ
  set d := S.F.natDegree
  set D : Polynomial CC :=
    ∑ i ∈ Finset.range d, Polynomial.C (c' i - S.F.coeff i) * Polynomial.X ^ i with hDdef
  set F₁ := S.F + D with hF₁
  have hδ : ∀ i, ‖c' i - S.F.coeff i‖ ≤ η := fun i => by rw [norm_sub_rev]; exact (hc'n i).le
  obtain ⟨hDx, hD'x⟩ := norm_eval_le_of_small_coeffs d (fun i => c' i - S.F.coeff i) hη0.le hδ
    (norm_x_le_one S)
  have hcoeffD : ∀ n, D.coeff n = if n < d then c' n - S.F.coeff n else 0 := by
    intro n
    rw [hDdef, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have hgaussFieldMem : ∀ z ∈ gaussRationalFunctionField S, z ∈ S.FF := fun z hz => coe_FF0_subset_FF S (gaussRationalFunctionField_subset_FF0 S hz)
  have hcoefCy : ∀ n, F₁.coeff n ∈ gaussRationalFunctionField S := by
    intro n
    rw [hF₁, Polynomial.coeff_add, hcoeffD]
    split_ifs with hn
    · rw [add_sub_cancel]; exact hc'Cy n
    · rw [add_zero]
      rcases (not_lt.1 hn).eq_or_lt with h | h
      · rw [← h, S.F_monic.coeff_natDegree]; exact (gaussRationalFunctionField S).one_mem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; exact (gaussRationalFunctionField S).zero_mem
  have hcoefn : ∀ n, ‖F₁.coeff n‖ ≤ 1 := by
    intro n
    rw [hF₁, Polynomial.coeff_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (S.F_coeff n).2 ?_)
    rw [hcoeffD]; split_ifs
    · exact (hδ n).trans hη1
    · simp
  have hF₁0 : F₁ ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff d) h
    simp only [hF₁, Polynomial.coeff_add, hcoeffD, lt_irrefl, if_false, add_zero,
      Polynomial.coeff_zero] at this
    rw [S.F_monic.coeff_natDegree] at this
    exact one_ne_zero this
  have hF₁x : F₁.eval S.x = D.eval S.x := by
    rw [hF₁, Polynomial.eval_add, S.F_root, zero_add]
  have hF₁'x : ‖F₁.derivative.eval S.x‖ = ‖S.de‖ := by
    rw [hF₁, Polynomial.derivative_add, Polynomial.eval_add]
    exact norm_add_eq_left_of_norm_lt (hD'x.trans_lt hηde)
  have hlt : ‖F₁.eval S.x‖ < ‖F₁.derivative.eval S.x‖ ^ 2 := by
    rw [hF₁x, hF₁'x]; exact hDx.trans_lt hηd
  obtain ⟨r, hr0, hrx, hrcl⟩ := exists_root_newton_of_norm_lt_sq F₁ hcoefn S.x (norm_x_le_one S) hlt S.FF
    (fun n => hgaussFieldMem _ (hcoefCy n)) (generator_x_mem_FF S)
  have hrFF : r ∈ S.FF := by
    have := hrcl; rwa [(isClosed_FF S).closure_eq] at this
  refine ⟨r, hrFF, ⟨F₁, hF₁0, hcoefCy, hr0⟩, ?_⟩
  refine hrx.trans ?_
  rw [hF₁x, hF₁'x]
  exact div_le_div_of_nonneg_right hDx hde0.le

theorem algebraicElementsDense_holds (S : gaussFieldSetting p CC) : algebraicElementsDenseAt S := by
  intro f hf e he
  obtain ⟨P, hPc, rfl⟩ := exists_polynomial_eval_x_of_mem_FF S f hf
  have hde0 : 0 < ‖S.de‖ := norm_pos_iff.2 (de_ne_zero_of_charZero S)
  have hde1 := gaussFieldSetting_norm_de_le_one S
  have hx1 : ∀ m : ℕ, ∃ x₁ ∈ S.FF, isAlgebraicOverSubfield (gaussRationalFunctionField S) x₁ ∧
      ‖x₁ - S.x‖ ≤ ‖S.de‖ * (1 / ((m : ℝ) + 1)) := by
    intro m
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    obtain ⟨x₁, h1, h2, h3⟩ := exists_algebraic_near_generator S (η := ‖S.de‖ ^ 2 / ((m : ℝ) + 2))
      (by positivity) (div_lt_self (by positivity) (by linarith))
    refine ⟨x₁, h1, h2, h3.trans ?_⟩
    rw [show ‖S.de‖ ^ 2 / ((m : ℝ) + 2) / ‖S.de‖ = ‖S.de‖ * (1 / ((m : ℝ) + 2)) by
      field_simp]
    gcongr
    linarith
  choose x₁ hx₁FF hx₁alg hx₁n using hx1
  have hb : ∀ (m i : ℕ), ∃ b ∈ gaussRationalFunctionField S, ‖P.coeff i - b‖ < 1 / ((m : ℝ) + 1) := by
    intro m i
    have hi : P.coeff i ∈ closure ((gaussRationalFunctionField S : Set CC)) := by
      have := hPc i
      rw [← SetLike.mem_coe, S.FF0_eq] at this
      exact this
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hi (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨b, hb, by rwa [dist_eq_norm] at hdist⟩
  choose b hbCy hbn using hb
  have hgaussFieldMem : ∀ z ∈ gaussRationalFunctionField S, z ∈ S.FF := fun z hz => coe_FF0_subset_FF S (gaussRationalFunctionField_subset_FF0 S hz)
  set f' : ℕ → CC := fun m => ∑ i ∈ Finset.range (P.natDegree + 1), b m i * x₁ m ^ i
    with hf'def
  have hlim : Filter.Tendsto f' Filter.atTop (nhds (P.eval S.x)) := by
    rw [Polynomial.eval_eq_sum_range]
    apply tendsto_finsetSum
    intro i _
    have hbi : Filter.Tendsto (fun m => b m i) Filter.atTop (nhds (P.coeff i)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun m => norm_nonneg _)
        (fun m => by rw [norm_sub_rev]; exact (hbn m i).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hxl : Filter.Tendsto x₁ Filter.atTop (nhds S.x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun m => norm_nonneg _) hx₁n ?_
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ‖S.de‖
    exact hbi.mul (hxl.pow i)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 hlim e he
  refine ⟨f' m, ?_, ?_, ?_⟩
  · exact S.FF.sum_mem (fun i _ => S.FF.mul_mem (hgaussFieldMem _ (hbCy m i)) (S.FF.pow_mem (hx₁FF m) i))
  · exact isAlgebraicOverSubfield_sum _ _ (fun i _ =>
      isAlgebraicOverSubfield_mul (isAlgebraicOverSubfield_of_mem (hbCy m i)) (isAlgebraicOverSubfield_pow (hx₁alg m) i))
  · have := hm m le_rfl
    rw [dist_eq_norm, norm_sub_rev] at this
    exact this.le

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
