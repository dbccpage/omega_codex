import Gln.AnabelianGeometry.TameKummerData.PowerSeriesIntegrality.Basic

namespace TameKummerData

open MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem coeff_bivariate_subst_eq_sum_Iic (u v F : PadicBivariateSeries p) (k : Fin 2 →₀ ℕ) :
    coeff k (B4subst p u v F) =
      ∑ n ∈ Finset.Iic k, coeff n F * coeff k (u ^ (n 0) * v ^ (n 1)) := rfl

theorem coeff_binomialPowSubOne (c : ℤ_[p]) (i : Fin 2) (k : Fin 2 →₀ ℕ) :
    coeff k (BinomialPowSubOne p c i) =
      if k = Finsupp.single i (k i) ∧ 1 ≤ k i then PadicBinomialCoeff p c (k i) else 0 := rfl

theorem padic_norm_sum_le_one {ι : Type*} (s : Finset ι) (x : ι → ℚ_[p]) (h : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    ‖∑ i ∈ s, x i‖ ≤ 1 :=
  Finset.sum_induction x (fun y => ‖y‖ ≤ 1)
    (fun a b ha hb => (Padic.nonarchimedean a b).trans (max_le ha hb)) (by simp) h

theorem finsupp_fin_two_le_iff (n k : Fin 2 →₀ ℕ) : n ≤ k ↔ n 0 ≤ k 0 ∧ n 1 ≤ k 1 := by
  rw [Finsupp.le_def, Fin.forall_fin_two]

theorem coeff_X_pow_mul_X_pow_mul (a b : ℕ) (Q : PadicBivariateSeries p) (k : Fin 2 →₀ ℕ) :
    coeff k ((X 0 : PadicBivariateSeries p) ^ a * X 1 ^ b * Q) =
      if a ≤ k 0 ∧ b ≤ k 1 then coeff (k - (Finsupp.single 0 a + Finsupp.single 1 b)) Q
      else 0 := by
  classical
  have hm : (X 0 : PadicBivariateSeries p) ^ a * X 1 ^ b = monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, mul_one]
  have hle : Finsupp.single 0 a + Finsupp.single 1 b ≤ k ↔ a ≤ k 0 ∧ b ≤ k 1 := by
    rw [finsupp_fin_two_le_iff]; simp
  rw [hm, coeff_monomial_mul, one_mul]
  by_cases h : a ≤ k 0 ∧ b ≤ k 1
  · rw [if_pos (hle.2 h), if_pos h]
  · rw [if_neg (mt hle.1 h), if_neg h]

theorem padicBinomialCoeff_one (c : ℤ_[p]) : PadicBinomialCoeff p c 1 = (c : ℚ_[p]) := by
  simp [PadicBinomialCoeff]

theorem binomialPowSubOne_eq_X_mul_factor (c : ℤ_[p]) (i : Fin 2) :
    ∃ Q : PadicBivariateSeries p, BinomialPowSubOne p c i = X i * Q ∧ constantCoeff Q = (c : ℚ_[p]) := by
  classical
  obtain ⟨Q, hQ⟩ : (X i : PadicBivariateSeries p) ∣ BinomialPowSubOne p c i := by
    rw [X_dvd_iff]
    intro m hm
    rw [coeff_binomialPowSubOne, if_neg (fun h => absurd h.2 (by omega))]
  refine ⟨Q, hQ, ?_⟩
  have h1 := congrArg (coeff (Finsupp.single i 1)) hQ
  rw [coeff_binomialPowSubOne, if_pos (by simp), Finsupp.single_eq_same, padicBinomialCoeff_one, X,
    coeff_monomial_mul, if_pos le_rfl, one_mul, tsub_self,
    coeff_zero_eq_constantCoeff_apply] at h1
  exact h1.symm

theorem exists_binomialPowSubOne_pow_mul_pow_eq (c : ℤ_[p]) (a b : ℕ) : ∃ Q : PadicBivariateSeries p, constantCoeff Q = (c : ℚ_[p]) ^ (a + b) ∧
    BinomialPowSubOne p c 0 ^ a * BinomialPowSubOne p c 1 ^ b = (X 0 : PadicBivariateSeries p) ^ a * X 1 ^ b * Q := by
  obtain ⟨Q0, h0, c0⟩ := binomialPowSubOne_eq_X_mul_factor c 0
  obtain ⟨Q1, h1, c1⟩ := binomialPowSubOne_eq_X_mul_factor c 1
  refine ⟨Q0 ^ a * Q1 ^ b, by rw [map_mul, map_pow, map_pow, c0, c1, pow_add], ?_⟩
  rw [h0, h1]; ring

theorem coeff_binomialPowSubOne_pow_mul_pow_of_not_le (c : ℤ_[p]) (a b : ℕ) (k : Fin 2 →₀ ℕ) (h : ¬(a ≤ k 0 ∧ b ≤ k 1)) :
    coeff k (BinomialPowSubOne p c 0 ^ a * BinomialPowSubOne p c 1 ^ b) = 0 := by
  obtain ⟨Q, -, hQ⟩ := exists_binomialPowSubOne_pow_mul_pow_eq c a b
  rw [hQ, coeff_X_pow_mul_X_pow_mul, if_neg h]

theorem coeff_binomialPowSubOne_pow_mul_pow_self (c : ℤ_[p]) (k : Fin 2 →₀ ℕ) :
    coeff k (BinomialPowSubOne p c 0 ^ (k 0) * BinomialPowSubOne p c 1 ^ (k 1)) = (c : ℚ_[p]) ^ (k 0 + k 1) := by
  obtain ⟨Q, hc, hQ⟩ := exists_binomialPowSubOne_pow_mul_pow_eq c (k 0) (k 1)
  have hk : Finsupp.single 0 (k 0) + Finsupp.single 1 (k 1) = k := by
    ext j; fin_cases j <;> simp
  rw [hQ, coeff_X_pow_mul_X_pow_mul, if_pos ⟨le_rfl, le_rfl⟩, hk, tsub_self,
    coeff_zero_eq_constantCoeff_apply, hc]

theorem constantCoeff_binomialPowSubOne (c : ℤ_[p]) (i : Fin 2) : constantCoeff (BinomialPowSubOne p c i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_binomialPowSubOne, if_neg]
  simp

theorem hasSubst_binomialPowSubOne (c : ℤ_[p]) : HasSubst (BinomialPowSubOne p c) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_binomialPowSubOne c)

theorem sig_eq_subst_binomialPowSubOne (c : ℤ_[p]) (F : PadicBivariateSeries p) : sig p c F = subst (BinomialPowSubOne p c) F := by
  classical
  ext k
  rw [coeff_subst (hasSubst_binomialPowSubOne c), sig, coeff_bivariate_subst_eq_sum_Iic,
    finsum_eq_sum_of_support_subset _ (s := Finset.Iic k)]
  · apply Finset.sum_congr rfl
    intro n _
    rw [smul_eq_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  · intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.coe_Iic, Set.mem_Iic]
    by_contra hnk
    apply hn
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
      coeff_binomialPowSubOne_pow_mul_pow_of_not_le c _ _ k (fun h => hnk ((finsupp_fin_two_le_iff n k).2 h)), smul_zero]


noncomputable abbrev padicBinomialSeries (c : ℤ_[p]) : PowerSeries ℚ_[p] := PowerSeries.binomialSeries ℚ_[p] c

theorem descPochhammer_smeval_eq_prod_padic (x : ℚ_[p]) (n : ℕ) :
    (descPochhammer ℤ n).smeval x = ∏ j ∈ Finset.range n, (x - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, Finset.prod_range_succ]
    simp

theorem coe_ringChoose_eq_inv_factorial_mul_prod (c : ℤ_[p]) (n : ℕ) :
    ((Ring.choose c n : ℤ_[p]) : ℚ_[p]) =
      (n.factorial : ℚ_[p])⁻¹ * ∏ j ∈ Finset.range n, ((c : ℚ_[p]) - j) := by
  have h := Ring.map_choose (padicIntInclusion (p := p)) c n
  rw [Ring.choose_eq_smul, descPochhammer_smeval_eq_prod_padic, smul_eq_mul] at h
  exact h

theorem padicBinomialCoeff_eq_ringChoose (c : ℤ_[p]) (n : ℕ) : PadicBinomialCoeff p c n = ((Ring.choose c n : ℤ_[p]) : ℚ_[p]) := by
  rw [coe_ringChoose_eq_inv_factorial_mul_prod, PadicBinomialCoeff, div_eq_inv_mul]

theorem coeff_padicBinomialSeries₂ (c : ℤ_[p]) (n : ℕ) :
    PowerSeries.coeff n (padicBinomialSeries c) = ((Ring.choose c n : ℤ_[p]) : ℚ_[p]) := by
  rw [PowerSeries.binomialSeries_coeff, Algebra.smul_def, mul_one, PadicInt.algebraMap_apply]

theorem binomialPowSubOne_eq_subst (c : ℤ_[p]) (i : Fin 2) :
    BinomialPowSubOne p c i = PowerSeries.subst (X i : PadicBivariateSeries p) (padicBinomialSeries c - 1) := by
  classical
  ext k
  rw [PowerSeries.coeff_subst_single, coeff_binomialPowSubOne, map_sub, PowerSeries.coeff_one,
    coeff_padicBinomialSeries₂]
  by_cases hk : k = Finsupp.single i (k i)
  · by_cases h1 : 1 ≤ k i
    · rw [if_pos ⟨hk, h1⟩, if_pos hk, if_neg (by omega), sub_zero, padicBinomialCoeff_eq_ringChoose]
    · have h0 : k i = 0 := by omega
      rw [if_neg (fun h => h1 h.2), if_pos hk, if_pos h0, h0, Ring.choose_zero_right]
      simp
  · rw [if_neg (fun h => hk h.1), if_neg hk]

theorem padicBinomialSeries_natCast₂ (n : ℕ) : padicBinomialSeries (n : ℤ_[p]) = (1 + PowerSeries.X) ^ n :=
  PowerSeries.binomialSeries_nat n

theorem hasSubst_X_padicBivariate (i : Fin 2) : PowerSeries.HasSubst (X i : PadicBivariateSeries p) := PowerSeries.HasSubst.X i

theorem sig_generator_eq_subst_padicBinomialSeries (c : ℤ_[p]) (i : Fin 2) :
    sig p c (B4T p i) = PowerSeries.subst (X i : PadicBivariateSeries p) (padicBinomialSeries c) := by
  rw [sig_eq_subst_binomialPowSubOne, B4T, ← coe_substAlgHom (hasSubst_binomialPowSubOne c), map_add, map_one,
    coe_substAlgHom, subst_X (hasSubst_binomialPowSubOne c), binomialPowSubOne_eq_subst,
    ← PowerSeries.coe_substAlgHom (hasSubst_X_padicBivariate i), map_sub, map_one]
  ring

theorem hasSubst_padicBinomialSeries_sub_one₂ (c : ℤ_[p]) : PowerSeries.HasSubst (padicBinomialSeries c - 1) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  rw [map_sub, PowerSeries.binomialSeries_constantCoeff, map_one, sub_self]

theorem X_dvd_padicBinomialSeries_sub_one (c : ℤ_[p]) : (PowerSeries.X : PowerSeries ℚ_[p]) ∣ (padicBinomialSeries c - 1) := by
  rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.binomialSeries_constantCoeff, map_one, sub_self]

theorem coeff_subst_padicBinomialSeries (c x : ℤ_[p]) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst (padicBinomialSeries c - 1) (padicBinomialSeries x)) =
      ∑ d ∈ Finset.range (n + 1),
        ((Ring.choose x d : ℤ_[p]) : ℚ_[p]) * PowerSeries.coeff n ((padicBinomialSeries c - 1) ^ d) := by
  rw [PowerSeries.coeff_subst' (hasSubst_padicBinomialSeries_sub_one₂ c),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro d _
    rw [smul_eq_mul, coeff_padicBinomialSeries₂]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply hd
    obtain ⟨V, hV⟩ := X_dvd_padicBinomialSeries_sub_one c
    rw [hV, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero]


theorem subst_padicBinomialSeries_eq_mul (c x : ℤ_[p]) : PowerSeries.subst (padicBinomialSeries c - 1) (padicBinomialSeries x) = padicBinomialSeries (c * x) := by
  ext n
  let a : ℕ → ℚ_[p] := fun d => PowerSeries.coeff n ((padicBinomialSeries c - 1) ^ d)
  let bp : ℕ → Polynomial ℚ_[p] := fun d => Polynomial.C ((d.factorial : ℚ_[p])⁻¹) *
    ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (j : ℚ_[p]))
  have hbp : ∀ d (y : ℚ_[p]),
      (bp d).eval y = (d.factorial : ℚ_[p])⁻¹ * ∏ j ∈ Finset.range d, (y - j) := by
    intro d y
    simp [bp, Polynomial.eval_prod]
  let P := ∑ d ∈ Finset.range (n + 1), Polynomial.C (a d) * bp d
  let Q := (bp n).comp (Polynomial.C (c : ℚ_[p]) * Polynomial.X)
  have hP : ∀ y : ℤ_[p], P.eval (y : ℚ_[p]) =
      PowerSeries.coeff n (PowerSeries.subst (padicBinomialSeries c - 1) (padicBinomialSeries y)) := by
    intro y
    rw [coeff_subst_padicBinomialSeries]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hbp,
      coe_ringChoose_eq_inv_factorial_mul_prod]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hQ : ∀ y : ℤ_[p], Q.eval (y : ℚ_[p]) = PowerSeries.coeff n (padicBinomialSeries (c * y)) := by
    intro y
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, hbp, coeff_padicBinomialSeries₂, coe_ringChoose_eq_inv_factorial_mul_prod, PadicInt.coe_mul]
  have hnat : ∀ m : ℕ, PowerSeries.subst (padicBinomialSeries c - 1) (padicBinomialSeries (m : ℤ_[p])) = padicBinomialSeries (c * (m : ℤ_[p])) := by
    intro m
    have h1 : (1 : PowerSeries ℚ_[p]) + (padicBinomialSeries c - 1) = padicBinomialSeries c := by ring
    rw [padicBinomialSeries_natCast₂, ← PowerSeries.coe_substAlgHom (hasSubst_padicBinomialSeries_sub_one₂ c), map_pow, map_add, map_one,
      PowerSeries.substAlgHom_X, h1]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one]
      exact (PowerSeries.binomialSeries_add _ _).symm
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ_[p])))
    rintro _ ⟨m, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have h1 := hP m
    have h2 := hQ m
    rw [PadicInt.coe_natCast] at h1 h2
    rw [h1, h2, hnat]
  rw [← hP, ← hQ, hPQ]

theorem subst_padicBinomialSeries_sub_one (c x : ℤ_[p]) :
    PowerSeries.subst (padicBinomialSeries c - 1) (padicBinomialSeries x - 1) = padicBinomialSeries (c * x) - 1 := by
  rw [← PowerSeries.coe_substAlgHom (hasSubst_padicBinomialSeries_sub_one₂ c), map_sub, map_one, PowerSeries.coe_substAlgHom,
    subst_padicBinomialSeries_eq_mul]

theorem subst_binomialPowSubOne_binomialPowSubOne (c x : ℤ_[p]) (s : Fin 2) :
    subst (BinomialPowSubOne p c) (BinomialPowSubOne p x s) = BinomialPowSubOne p (c * x) s := by
  have hs := hasSubst_X_padicBivariate (p := p) s
  have hs' := hs.const
  have e1 : subst (BinomialPowSubOne p c) (BinomialPowSubOne p x s) =
      PowerSeries.subst (BinomialPowSubOne p c s) (padicBinomialSeries x - 1) := by
    rw [binomialPowSubOne_eq_subst x s, PowerSeries.subst_def, PowerSeries.subst_def,
      subst_comp_subst_apply hs' (hasSubst_binomialPowSubOne c)]
    congr 1
    funext _
    exact subst_X (hasSubst_binomialPowSubOne c) s
  rw [e1, binomialPowSubOne_eq_subst c s, ← PowerSeries.subst_comp_subst_apply (hasSubst_padicBinomialSeries_sub_one₂ c) hs, subst_padicBinomialSeries_sub_one,
    ← binomialPowSubOne_eq_subst]


theorem padicBinomialSeries_add₂ (x y : ℤ_[p]) : padicBinomialSeries (x + y) = padicBinomialSeries x * padicBinomialSeries y :=
  PowerSeries.binomialSeries_add _ _

theorem d_sig_add (c : ℤ_[p]) (F G : PadicBivariateSeries p) : sig p c (F + G) = sig p c F + sig p c G := by
  simp only [sig_eq_subst_binomialPowSubOne, ← coe_substAlgHom (hasSubst_binomialPowSubOne c), map_add]
theorem d_sig_mul (c : ℤ_[p]) (F G : PadicBivariateSeries p) : sig p c (F * G) = sig p c F * sig p c G := by
  simp only [sig_eq_subst_binomialPowSubOne, ← coe_substAlgHom (hasSubst_binomialPowSubOne c), map_mul]
theorem d_sig_one (c : ℤ_[p]) : sig p c 1 = 1 := by
  simp only [sig_eq_subst_binomialPowSubOne, ← coe_substAlgHom (hasSubst_binomialPowSubOne c), map_one]
theorem d_sig_C (c : ℤ_[p]) (a : ℚ_[p]) : sig p c (C a) = C a := by
  rw [sig_eq_subst_binomialPowSubOne, subst_C]
theorem d_sig_neg (c : ℤ_[p]) (F : PadicBivariateSeries p) : sig p c (-F) = -sig p c F := by
  simp only [sig_eq_subst_binomialPowSubOne, ← coe_substAlgHom (hasSubst_binomialPowSubOne c), map_neg]
theorem d_sig_sub (c : ℤ_[p]) (F G : PadicBivariateSeries p) : sig p c (F - G) = sig p c F - sig p c G := by
  simp only [sig_eq_subst_binomialPowSubOne, ← coe_substAlgHom (hasSubst_binomialPowSubOne c), map_sub]
theorem d_sig_pow (c : ℤ_[p]) (F : PadicBivariateSeries p) (n : ℕ) : sig p c (F ^ n) = sig p c F ^ n := by
  simp only [sig_eq_subst_binomialPowSubOne, ← coe_substAlgHom (hasSubst_binomialPowSubOne c), map_pow]
theorem d_sig_sum (c : ℤ_[p]) {ι : Type*} (s : Finset ι) (F : ι → PadicBivariateSeries p) :
    sig p c (∑ i ∈ s, F i) = ∑ i ∈ s, sig p c (F i) := by
  simp only [sig_eq_subst_binomialPowSubOne, ← coe_substAlgHom (hasSubst_binomialPowSubOne c), map_sum]
theorem d_sig_prod (c : ℤ_[p]) {ι : Type*} (s : Finset ι) (F : ι → PadicBivariateSeries p) :
    sig p c (∏ i ∈ s, F i) = ∏ i ∈ s, sig p c (F i) := by
  simp only [sig_eq_subst_binomialPowSubOne, ← coe_substAlgHom (hasSubst_binomialPowSubOne c), map_prod]
theorem d_sig_const (c : ℤ_[p]) (F : PadicBivariateSeries p) : constantCoeff (sig p c F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, sig,
    coeff_bivariate_subst_eq_sum_Iic, Finset.sum_eq_single 0]
  · simp
  · intro n hn hn0
    exact absurd (le_antisymm (Finset.mem_Iic.1 hn) zero_le) hn0
  · intro h
    exact absurd (Finset.mem_Iic.2 le_rfl) h
theorem d_sig_inv (c : ℤ_[p]) (F : PadicBivariateSeries p) (h : constantCoeff F = 1) :
    sig p c F⁻¹ = (sig p c F)⁻¹ := by
  have hm := d_sig_mul c F F⁻¹
  rw [d_mul_inv h, d_sig_one] at hm
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [d_sig_const, h]; exact one_ne_zero), mul_comm,
    ← hm]
theorem d_sig_id (F : PadicBivariateSeries p) : sig p 1 F = F := by
  have hX : BinomialPowSubOne p 1 = X := by
    funext i
    have h1 : (1 : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := Nat.cast_one.symm
    rw [binomialPowSubOne_eq_subst, h1, padicBinomialSeries_natCast₂, pow_one, add_sub_cancel_left,
      PowerSeries.subst_X (hasSubst_X_padicBivariate i)]
  rw [sig_eq_subst_binomialPowSubOne, hX, subst_self]
  rfl
theorem d_sig_sig (c c' : ℤ_[p]) (F : PadicBivariateSeries p) : sig p c (sig p c' F) = sig p (c * c') F := by
  rw [sig_eq_subst_binomialPowSubOne, sig_eq_subst_binomialPowSubOne, sig_eq_subst_binomialPowSubOne, subst_comp_subst_apply (hasSubst_binomialPowSubOne c')
    (hasSubst_binomialPowSubOne c)]
  congr 1
  funext s
  exact subst_binomialPowSubOne_binomialPowSubOne c c' s
theorem d_sig_iter (c : ℤ_[p]) (n : ℕ) (F : PadicBivariateSeries p) : (sig p c)^[n] F = sig p (c ^ n) F := by
  induction n generalizing F with
  | zero => rw [Function.iterate_zero_apply, pow_zero, d_sig_id]
  | succ n ih => rw [Function.iterate_succ_apply, ih, d_sig_sig, pow_succ]
theorem d_sig_nat_T (n : ℕ) (i : Fin 2) : sig p (n : ℤ_[p]) (B4T p i) = B4T p i ^ n := by
  rw [sig_generator_eq_subst_padicBinomialSeries, padicBinomialSeries_natCast₂, ← PowerSeries.coe_substAlgHom (hasSubst_X_padicBivariate i), map_pow,
    map_add, map_one, PowerSeries.substAlgHom_X, B4T]
theorem d_sig_T_add (x y : ℤ_[p]) (i : Fin 2) :
    sig p (x + y) (B4T p i) = sig p x (B4T p i) * sig p y (B4T p i) := by
  rw [sig_generator_eq_subst_padicBinomialSeries, sig_generator_eq_subst_padicBinomialSeries, sig_generator_eq_subst_padicBinomialSeries, padicBinomialSeries_add₂,
    PowerSeries.subst_mul (hasSubst_X_padicBivariate i)]
theorem d_sig_integ (c : ℤ_[p]) {F : PadicBivariateSeries p} (h : Integ p F) : Integ p (sig p c F) := by
  have hu : ∀ i, Integ p (BinomialPowSubOne p c i) := by
    intro i k
    rw [coeff_binomialPowSubOne]
    split_ifs
    · rw [padicBinomialCoeff_eq_ringChoose]; exact PadicInt.norm_le_one _
    · rw [norm_zero]; exact zero_le_one
  intro k
  rw [sig, coeff_bivariate_subst_eq_sum_Iic]
  apply padic_norm_sum_le_one
  intro n _
  rw [norm_mul]
  exact mul_le_one₀ (h n) (norm_nonneg _)
    (d_integ_mul (d_integ_pow (hu 0) _) (d_integ_pow (hu 1) _) k)
theorem d_sig_ord (c : ℤ_[p]) {r : ℕ} {F : PadicBivariateSeries p} (h : dOrd p r F) : dOrd p r (sig p c F) := by
  intro k hk
  rw [sig, coeff_bivariate_subst_eq_sum_Iic]
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_Iic, finsupp_fin_two_le_iff] at hn
  rw [h n (by omega), zero_mul]
theorem d_sig_lead (c : ℤ_[p]) {r : ℕ} {F : PadicBivariateSeries p} (h : dOrd p r F) :
    dOrd p (r + 1) (sig p c F - C ((c : ℚ_[p]) ^ r) * F) := by
  intro k hk
  rw [map_sub, coeff_C_mul]
  by_cases hkr : k 0 + k 1 < r
  · rw [d_sig_ord c h k hkr, h k hkr, mul_zero, sub_zero]
  · have hr : k 0 + k 1 = r := by omega
    rw [sig, coeff_bivariate_subst_eq_sum_Iic, Finset.sum_eq_single k]
    · rw [coeff_binomialPowSubOne_pow_mul_pow_self, hr]; ring
    · intro n hn hnk
      rw [Finset.mem_Iic, finsupp_fin_two_le_iff] at hn
      have hne : n 0 ≠ k 0 ∨ n 1 ≠ k 1 := by
        by_contra hc
        apply hnk
        ext j
        fin_cases j
        · by_contra h0; exact hc (Or.inl h0)
        · by_contra h1; exact hc (Or.inr h1)
      rw [h n (by omega), zero_mul]
    · intro hk'
      exact absurd (Finset.mem_Iic.2 le_rfl) hk'
theorem d_sig_local (c : ℤ_[p]) {F G : PadicBivariateSeries p} {k : Fin 2 →₀ ℕ}
    (h : ∀ n ≤ k, coeff n F = coeff n G) : coeff k (sig p c F) = coeff k (sig p c G) := by
  rw [sig, sig, coeff_bivariate_subst_eq_sum_Iic, coeff_bivariate_subst_eq_sum_Iic]
  apply Finset.sum_congr rfl
  intro n hn
  rw [h n (Finset.mem_Iic.1 hn)]

end TameKummerData
