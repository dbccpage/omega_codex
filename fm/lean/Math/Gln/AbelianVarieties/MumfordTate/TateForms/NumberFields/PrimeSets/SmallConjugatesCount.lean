import Mathlib

namespace MumfordTateTateForms
variable {p : ℕ} [Fact p.Prime]

theorem norm_le_one_of_int {x : ℂ_[p]} (h : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  obtain ⟨f, hm, hf⟩ := h
  by_contra hx
  push_neg at hx
  have hx0 : (1 : ℝ) ≤ ‖x‖ := hx.le
  rw [hm.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum] at hf
  set n := f.natDegree
  have hS : ‖∑ i ∈ Finset.range n, Polynomial.eval₂ (algebraMap ℤ ℂ_[p]) x
      (Polynomial.C (f.coeff i) * Polynomial.X ^ i)‖ ≤ ‖x‖ ^ (n - 1) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, norm_mul, norm_pow]
    have h1 : ‖(algebraMap ℤ ℂ_[p]) (f.coeff i)‖ ≤ 1 := by
      rw [eq_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ _
    have h2 : ‖x‖ ^ i ≤ ‖x‖ ^ (n - 1) := pow_le_pow_right₀ hx0 (by omega)
    calc ‖(algebraMap ℤ ℂ_[p]) (f.coeff i)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) := by
          gcongr
      _ = _ := one_mul _
  have hxn : x ^ n = -∑ i ∈ Finset.range n, Polynomial.eval₂ (algebraMap ℤ ℂ_[p]) x
      (Polynomial.C (f.coeff i) * Polynomial.X ^ i) := eq_neg_of_add_eq_zero_left hf
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0] at hf; simp at hf
  · have := congrArg norm hxn
    rw [norm_neg, norm_pow] at this
    have h3 : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ hx (by omega)
    linarith

theorem inv_le_norm_fact (n : ℕ) : ((p : ℝ) ^ n)⁻¹ ≤ ‖(n.factorial : ℂ_[p])‖ := by
  have hp := (Fact.out : p.Prime)
  have h1 : ‖(n.factorial : ℂ_[p])‖ = ‖((n.factorial : ℚ) : ℚ_[p])‖ := by
    rw [← PadicComplex.norm_extends']; congr 1; simp
  have hne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hv : padicValRat p (n.factorial : ℚ) ≤ n := by
    rw [padicValRat.of_nat]; exact_mod_cast padicValNat_factorial_le (p := p) n
  rw [h1, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hne]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  push_cast
  rw [← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ hp1 (by linarith)

theorem exists_padic_coeffs_bound_of_mem_closure {K J : Type} [Field K] [CharZero K] [Fintype J] (ι : K →+* ℂ_[p]) (b : Module.Basis J ℚ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure (Set.range ι), ∃ t : J → ℚ_[p],
      x = ∑ i, t i • ι (b i) ∧ ∀ i, ‖t i‖ ≤ C * ‖x‖ := by
  classical
  let F : (J → ℚ_[p]) →ₗ[ℚ_[p]] ℂ_[p] :=
    { toFun := fun t => ∑ i, t i • ι (b i)
      map_add' := by intro s t; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c t; simp [Finset.smul_sum, smul_smul] }
  have hF : ∀ t, F t = ∑ i, t i • ι (b i) := fun t => rfl
  have hclosed : IsClosed ((LinearMap.range F : Submodule ℚ_[p] ℂ_[p]) : Set ℂ_[p]) :=
    Submodule.closed_of_finiteDimensional _
  have hsub : Set.range ι ⊆ (LinearMap.range F : Set ℂ_[p]) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨fun i => ((b.repr k i : ℚ) : ℚ_[p]), ?_⟩
    rw [hF]
    conv_rhs => rw [← b.sum_repr k]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.smul_def, map_mul, map_ratCast, Algebra.smul_def, map_ratCast]
  have hcl : closure (Set.range ι) ⊆ (LinearMap.range F : Set ℂ_[p]) :=
    closure_minimal hsub hclosed
  obtain ⟨g, hg⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let G : (LinearMap.range F) →L[ℚ_[p]] (J → ℚ_[p]) := ⟨g, LinearMap.continuous_of_finiteDimensional g⟩
  refine ⟨‖G‖, norm_nonneg _, fun x hx => ?_⟩
  let v : LinearMap.range F := ⟨x, hcl hx⟩
  refine ⟨g v, ?_, fun i => ?_⟩
  · have h1 := congrArg (fun w : LinearMap.range F => (w : ℂ_[p])) (LinearMap.congr_fun hg v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.codRestrict_apply] at h1
    rw [← hF]
    exact h1.symm
  · calc ‖g v i‖ ≤ ‖g v‖ := norm_le_pi_norm (g v) i
      _ = ‖G v‖ := rfl
      _ ≤ ‖G‖ * ‖v‖ := G.le_opNorm v
      _ = ‖G‖ * ‖x‖ := rfl

theorem cut_padic {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ_[p]) : ∃ c : ℕ, ∀ (x : ℂ_[p]) (a M : ℕ),
    x ∈ closure (Set.range ι) → ‖x‖ ≤ p ^ a → ∃ y : K, IsIntegral ℤ y ∧ (∀ σ : K →+* ℂ, ‖σ y‖ ≤ p ^ (M + a + 2 * c)) ∧
      ‖x - ι (y / p ^ (a + c))‖ ≤ ((p : ℝ) ^ M)⁻¹ := by
  classical
  have hp := (Fact.out : p.Prime)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let b := NumberField.integralBasis K
  have hbint : ∀ i, IsIntegral ℤ (b i) := fun i => by
    simp only [b, NumberField.integralBasis_apply]; exact NumberField.RingOfIntegers.isIntegral_coe _
  obtain ⟨C, hC0, hC⟩ := exists_padic_coeffs_bound_of_mem_closure ι b
  set B : ℝ := ∑ σ : K →+* ℂ, ∑ i, ‖σ (b i)‖ with hB
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (max C B) hp1
  have hCc : C ≤ (p : ℝ) ^ c := (le_max_left _ _).trans hc.le
  have hBc : B ≤ (p : ℝ) ^ c := (le_max_right _ _).trans hc.le
  refine ⟨c, fun x a M hx hxa => ?_⟩
  obtain ⟨t, hxt, ht⟩ := hC x hx
  set P : ℚ_[p] := (p : ℚ_[p]) ^ (a + c) with hP
  have hPn : ‖P‖ = ((p : ℝ) ^ (a + c))⁻¹ := by rw [hP, norm_pow, Padic.norm_p, inv_pow]
  have hP0 : P ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hxa' : ‖x‖ ≤ (p : ℝ) ^ a := by exact_mod_cast hxa
  have hu : ∀ i, ‖P * t i‖ ≤ 1 := by
    intro i
    rw [norm_mul, hPn]
    have h1 : ‖t i‖ ≤ (p : ℝ) ^ c * (p : ℝ) ^ a :=
      (ht i).trans (mul_le_mul hCc hxa' (norm_nonneg _) (by positivity))
    have hpos : (0 : ℝ) < (p : ℝ) ^ (a + c) := pow_pos hp0 _
    rw [inv_mul_le_iff₀ hpos, mul_one, pow_add, mul_comm]
    exact h1
  let u : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K) → ℤ_[p] := fun i => ⟨P * t i, hu i⟩
  obtain ⟨N, hN⟩ : ∃ N, N = M + a + c := ⟨_, rfl⟩
  let n := fun i => PadicInt.appr (u i) N
  have hnlt : ∀ i, ((n i : ℕ) : ℝ) ≤ (p : ℝ) ^ N := fun i => by
    have := PadicInt.appr_lt (u i) N
    exact_mod_cast this.le
  have hun : ∀ i, ‖P * t i - (n i : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
    intro i
    have h := (PadicInt.norm_le_pow_iff_mem_span_pow (u i - (n i : ℤ_[p])) N).mpr (PadicInt.appr_spec N (u i))
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at h
    exact h
  refine ⟨∑ i, (n i : K) * b i, ?_, ?_, ?_⟩
  · refine IsIntegral.sum _ fun i _ => ?_
    have e : ((n i : ℕ) : K) = algebraMap ℤ K (n i) := by simp
    rw [e]
    exact isIntegral_algebraMap.mul (hbint i)
  · intro σ
    have hsum : ∑ i, ‖σ (b i)‖ ≤ B :=
      Finset.single_le_sum (f := fun τ : K →+* ℂ => ∑ i, ‖τ (b i)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ σ)
    rw [map_sum]
    calc ‖∑ i, σ ((n i : K) * b i)‖ ≤ ∑ i, ‖σ ((n i : K) * b i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (p : ℝ) ^ N * ‖σ (b i)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (hnlt i) (norm_nonneg _)
      _ = (p : ℝ) ^ N * ∑ i, ‖σ (b i)‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ (p : ℝ) ^ N * (p : ℝ) ^ c :=
          mul_le_mul_of_nonneg_left (hsum.trans hBc) (pow_pos hp0 _).le
      _ = _ := by rw [hN, ← pow_add]; push_cast; ring_nf
  · have hιb : ∀ i, ‖ι (b i)‖ ≤ 1 := fun i =>
      norm_le_one_of_int ((hbint i).map_of_comp_eq (RingHom.id ℤ) ι (RingHom.ext_int _ _))
    have hdiff : x - ι ((∑ i, (n i : K) * b i) / (p : K) ^ (a + c)) =
        ∑ i, (t i - (n i : ℚ_[p]) / P) • ι (b i) := by
      rw [hxt, map_div₀, map_sum, map_pow, map_natCast, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_smul, Algebra.smul_def ((n i : ℚ_[p]) / P), map_div₀, map_natCast, hP, map_pow,
        map_natCast, map_mul, map_natCast]
      ring
    rw [hdiff]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    rw [norm_smul]
    have h1 : ‖t i - (n i : ℚ_[p]) / P‖ ≤ ((p : ℝ) ^ M)⁻¹ := by
      have e : t i - (n i : ℚ_[p]) / P = (P * t i - n i) / P := by field_simp
      rw [e, norm_div, hPn, div_le_iff₀ (inv_pos.mpr (pow_pos hp0 _))]
      refine (hun i).trans (le_of_eq ?_)
      rw [zpow_neg, zpow_natCast, hN, ← mul_inv, ← pow_add]
      ring_nf
    calc ‖t i - (n i : ℚ_[p]) / P‖ * ‖ι (b i)‖ ≤ ((p : ℝ) ^ M)⁻¹ * 1 :=
          mul_le_mul h1 (hιb i) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _

theorem gauss_padic (z : ℂ) (R y : ℕ) : ∃ a b : ℤ,
    ‖z - p ^ R * (a + b * Complex.I) / (1 + p ^ (R + y))‖ ≤ ((p : ℝ) ^ y)⁻¹ := by
  have hp := (Fact.out : p.Prime)
  set N : ℂ := 1 + (p : ℂ) ^ (R + y) with hN
  have hNr : N = ((1 + (p : ℝ) ^ (R + y) : ℝ) : ℂ) := by rw [hN]; push_cast; ring
  have hpos : (0 : ℝ) < 1 + (p : ℝ) ^ (R + y) := by positivity
  have hN0 : N ≠ 0 := by rw [hNr]; exact_mod_cast hpos.ne'
  have hpR : (p : ℂ) ^ R ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  set w : ℂ := z * N / (p : ℂ) ^ R
  refine ⟨round w.re, round w.im, ?_⟩
  have hz : z - p ^ R * (round w.re + round w.im * Complex.I) / N =
      ((p : ℂ) ^ R / N) * (w - (round w.re + round w.im * Complex.I)) := by
    simp only [w]; field_simp
  rw [hz, norm_mul]
  have hw : ‖w - (round w.re + round w.im * Complex.I)‖ ≤ 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re,
      Complex.intCast_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
    have a1 := abs_sub_round w.re
    have a2 := abs_sub_round w.im
    simp only [mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add]
    linarith
  have hq : ‖(p : ℂ) ^ R / N‖ ≤ ((p : ℝ) ^ y)⁻¹ := by
    rw [norm_div, hNr, Complex.norm_real, norm_pow, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_pos hpos]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hy : (0 : ℝ) < (p : ℝ) ^ y := by positivity
    rw [div_le_iff₀ hpos, pow_add, inv_mul_eq_div, le_div_iff₀ hy]
    linarith
  calc ‖(p : ℂ) ^ R / N‖ * ‖w - (round w.re + round w.im * Complex.I)‖ ≤ ((p : ℝ) ^ y)⁻¹ * 1 :=
        mul_le_mul hq hw (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

theorem inv_abs_le_padicComplex_norm_intCast {m : ℤ} (hm : m ≠ 0) : (|(m : ℝ)|)⁻¹ ≤ ‖(m : ℂ_[p])‖ := by
  have hp := (Fact.out : p.Prime)
  have h1 : ‖(m : ℂ_[p])‖ = ‖((m : ℚ) : ℚ_[p])‖ := by
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]) m, norm_algebraMap', Rat.cast_intCast]
  have hne : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  rw [h1, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hne, padicValRat.of_int]
  have hdvd : ((p : ℤ) ^ padicValInt p m) ∣ m := padicValInt_dvd m
  have hle : ((p : ℤ) ^ padicValInt p m) ≤ |m| :=
    Int.le_of_dvd (abs_pos.mpr hm) ((dvd_abs _ _).mpr hdvd)
  have hle' : ((p : ℝ) ^ padicValInt p m) ≤ |(m : ℝ)| := by exact_mod_cast hle
  have hpv : (0 : ℝ) < (p : ℝ) ^ padicValInt p m := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  push_cast
  rw [zpow_neg, zpow_natCast]
  exact inv_anti₀ hpv hle'

open Classical in
theorem mul_card_small_conjugates_le {L I : Type} [Field L] [NumberField L] [Fintype I] (io : ℂ →+* ℂ_[p])
    (σ : I → L →+* ℂ) (inj : Function.Injective σ) (a : L) {h t : ℝ}
    (ha : a ≠ 0 ∧ IsIntegral ℤ a ∧ ∀ τ : L →+* ℂ, ‖τ a‖ ≤ Real.exp h) :
    t * ((Finset.univ.filter fun i => ‖io (σ i a)‖ ≤ Real.exp (-t)).card : ℝ) ≤
      h * Module.finrank ℚ L := by
  obtain ⟨ha0, hai, hah⟩ := ha
  set S := Finset.univ.filter fun i => ‖io (σ i a)‖ ≤ Real.exp (-t) with hS
  have hPn : ∏ τ : L →+* ℂ, τ a = ((Algebra.norm ℚ a : ℚ) : ℂ) := by
    rw [show ((Algebra.norm ℚ a : ℚ) : ℂ) = algebraMap ℚ ℂ (Algebra.norm ℚ a) from
      (eq_ratCast _ _).symm, Algebra.norm_eq_prod_embeddings ℚ ℂ a]
    exact Fintype.prod_equiv (RingHom.equivRatAlgHom L ℂ) (fun τ => τ a) (fun τ => τ a)
      (fun _ => by simp [RingHom.equivRatAlgHom_apply])
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_norm (K := ℚ) hai)
  have hn0 : Algebra.norm ℚ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha0
  have hm' : (m : ℚ) = Algebra.norm ℚ a := by simpa using hm
  have hm0 : m ≠ 0 := by rintro rfl; exact hn0 (by simpa using hm'.symm)
  have hPm : ∏ τ : L →+* ℂ, τ a = (m : ℂ) := by rw [hPn, ← hm']; push_cast; rfl
  have hmabs : |(m : ℝ)| ≤ Real.exp (Module.finrank ℚ L * h) := by
    have e1 : |(m : ℝ)| = ∏ τ : L →+* ℂ, ‖τ a‖ := by
      rw [← norm_prod, hPm, Complex.norm_intCast]
    rw [e1, Real.exp_nat_mul, ← NumberField.Embeddings.card L ℂ, ← Finset.card_univ,
      ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun τ _ => hah τ)
  have hmpos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm0)
  have hlow : Real.exp (-(Module.finrank ℚ L * h)) ≤ ∏ τ : L →+* ℂ, ‖io (τ a)‖ := by
    rw [← norm_prod, ← map_prod, hPm, map_intCast, Real.exp_neg]
    exact (inv_anti₀ hmpos hmabs).trans (inv_abs_le_padicComplex_norm_intCast hm0)
  have hle1 : ∀ τ : L →+* ℂ, ‖io (τ a)‖ ≤ 1 := fun τ =>
    norm_le_one_of_int
      (((hai.map_of_comp_eq (RingHom.id ℤ) τ (RingHom.ext_int _ _)).map_of_comp_eq (RingHom.id ℤ) io
        (RingHom.ext_int _ _)))
  have hup : ∏ τ : L →+* ℂ, ‖io (τ a)‖ ≤ Real.exp (S.card * (-t)) := by
    rw [← Finset.prod_mul_prod_compl (S.image σ)]
    have hc : ∏ τ ∈ (S.image σ)ᶜ, ‖io (τ a)‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun τ _ => hle1 τ)
    have hA : ∏ τ ∈ S.image σ, ‖io (τ a)‖ ≤ Real.exp (S.card * (-t)) := by
      rw [Finset.prod_image (fun i _ j _ hij => inj hij), Real.exp_nat_mul, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    calc (∏ τ ∈ S.image σ, ‖io (τ a)‖) * ∏ τ ∈ (S.image σ)ᶜ, ‖io (τ a)‖
        ≤ (∏ τ ∈ S.image σ, ‖io (τ a)‖) * 1 :=
          mul_le_mul_of_nonneg_left hc (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hA
  have := Real.exp_le_exp.mp (hlow.trans hup)
  linarith

theorem count_small {L X I : Type} [Field L] [NumberField L] [Fintype X] [Fintype I] (io : ℂ →+* ℂ_[p])
    (σ : I → L →+* ℂ) (inj : Function.Injective σ) (r : I → X → X) (hr : ∀ i, Function.Surjective (r i)) (den : X → L)
    {h t : ℝ} (ht : 0 ≤ t) (hd : ∀ x, den x ≠ 0 ∧ IsIntegral ℤ (den x) ∧ ∀ τ : L →+* ℂ, ‖τ (den x)‖ ≤ Real.exp h)
    (Bad : Finset X) (hB : ∀ i x, r i x ∈ Bad → ‖io (σ i (den x))‖ ≤ Real.exp (-t)) :
    Fintype.card I * Bad.card * t ≤ h * Module.finrank ℚ L * Fintype.card X := by
  classical
  have key := fun x => mul_card_small_conjugates_le (t := t) io σ inj (den x) (hd x)
  have h1 : ∀ i, Bad.card ≤
      (Finset.univ.filter fun x => ‖io (σ i (den x))‖ ≤ Real.exp (-t)).card := by
    intro i
    calc Bad.card ≤ ((Finset.univ.filter fun x => r i x ∈ Bad).image (r i)).card := by
          apply Finset.card_le_card
          intro b hb
          obtain ⟨x, rfl⟩ := hr i b
          exact Finset.mem_image.mpr ⟨x, by simpa using hb, rfl⟩
      _ ≤ (Finset.univ.filter fun x => r i x ∈ Bad).card := Finset.card_image_le
      _ ≤ _ := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hB i x hx
  have hcount : Fintype.card I * Bad.card ≤
      ∑ x, (Finset.univ.filter fun i => ‖io (σ i (den x))‖ ≤ Real.exp (-t)).card := by
    calc Fintype.card I * Bad.card = ∑ _i : I, Bad.card := by
          simp [Finset.sum_const, Finset.card_univ]
      _ ≤ ∑ i : I, (Finset.univ.filter fun x => ‖io (σ i (den x))‖ ≤ Real.exp (-t)).card :=
          Finset.sum_le_sum (fun i _ => h1 i)
      _ = ∑ x, (Finset.univ.filter fun i => ‖io (σ i (den x))‖ ≤ Real.exp (-t)).card := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
  have hcountR : (Fintype.card I : ℝ) * Bad.card ≤
      ∑ x, ((Finset.univ.filter fun i => ‖io (σ i (den x))‖ ≤ Real.exp (-t)).card : ℝ) := by
    exact_mod_cast hcount
  calc (Fintype.card I : ℝ) * Bad.card * t = t * ((Fintype.card I : ℝ) * Bad.card) := by ring
    _ ≤ t * ∑ x, ((Finset.univ.filter fun i => ‖io (σ i (den x))‖ ≤ Real.exp (-t)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcountR ht
    _ = ∑ x, t * ((Finset.univ.filter fun i => ‖io (σ i (den x))‖ ≤ Real.exp (-t)).card : ℝ) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _x : X, h * (Module.finrank ℚ L : ℝ) := Finset.sum_le_sum (fun x _ => key x)
    _ = h * Module.finrank ℚ L * Fintype.card X := by
        simp [Finset.sum_const, Finset.card_univ]; ring

end MumfordTateTateForms
