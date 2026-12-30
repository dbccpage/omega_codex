import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField Filter Topology
section
variable {K : Type} [Field K] [NumberField K]

open Classical in
private def restrictCoprimeIdeals (F : Ideal (𝓞 K) → ℂ) (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : ℂ :=
  if ∀ p ∈ S, p.IsMaximal → ¬ I ≤ p then F I else 0

open Classical in
private def restrictMaximalIdeals (F : Ideal (𝓞 K) → ℂ) (q : Ideal (𝓞 K)) : ℂ := if q.IsMaximal then F q else 0

omit [NumberField K] in
private theorem norm_restrictCoprimeIdeals_le (F : Ideal (𝓞 K) → ℂ) (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : ‖restrictCoprimeIdeals F S I‖ ≤ ‖F I‖ := by
  unfold restrictCoprimeIdeals; split_ifs <;> simp

private theorem prod_one_sub_mul_tsum_eq_tsum_restrictCoprimeIdeals (F : Ideal (𝓞 K) → ℂ) (hm : ∀ I J, F (I * J) = F I * F J) (hs : Summable fun I => ‖F I‖)
    (S : Finset (Ideal (𝓞 K))) : (∏ q ∈ S, (1 - restrictMaximalIdeals F q)) * ∑' I, F I = ∑' I, restrictCoprimeIdeals F S I := by
  classical
  have sm : ∀ T, Summable (restrictCoprimeIdeals F T) := fun T => Summable.of_norm_bounded hs (norm_restrictCoprimeIdeals_le F T)
  induction S using Finset.induction_on with
  | empty => simp [restrictCoprimeIdeals]
  | insert p S hp ih =>
    rw [Finset.prod_insert hp, mul_assoc, ih]
    by_cases h : p.IsMaximal
    · have e1 : ∑' I, (restrictCoprimeIdeals F S I - restrictCoprimeIdeals F (insert p S) I) = F p * ∑' I, restrictCoprimeIdeals F S I := by
        rw [← tsum_mul_left, ← (mul_right_injective₀ (ringOfIntegers_ne_bot_of_isMaximal h)).tsum_eq (f := fun I => restrictCoprimeIdeals F S I - restrictCoprimeIdeals F (insert p S) I)]
        · refine tsum_congr fun J => ?_
          have a : ¬ ∀ q ∈ insert p S, q.IsMaximal → ¬ p * J ≤ q := fun a => a p (Finset.mem_insert_self _ _) h Ideal.mul_le_left
          have b : (∀ q ∈ S, q.IsMaximal → ¬ p * J ≤ q) ↔ ∀ q ∈ S, q.IsMaximal → ¬ J ≤ q := by
            refine forall_congr' fun q => forall_congr' fun hq => forall_congr' fun hq' => not_congr ?_
            rw [hq'.isPrime.mul_le]
            refine or_iff_right fun c => hp ?_
            rwa [h.eq_of_le hq'.ne_top c]
          simp only [restrictCoprimeIdeals]
          rw [if_neg a, sub_zero, hm, mul_ite, mul_zero]
          exact if_congr b rfl rfl
        · intro I hI
          by_cases c : I ≤ p
          · obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 c
            exact ⟨J, hJ.symm⟩
          · exact absurd (by simp [restrictCoprimeIdeals, c]) hI
      rw [(sm _).tsum_sub (sm _)] at e1
      simp only [restrictMaximalIdeals, if_pos h]
      linear_combination e1
    · simp [restrictMaximalIdeals, restrictCoprimeIdeals, h]

private theorem tendsto_eulerProduct_mul_tsum_nhds_one (F : Ideal (𝓞 K) → ℂ) (hm : ∀ I J, F (I * J) = F I * F J) (h1 : F ⊤ = 1) (hs : Summable fun I => ‖F I‖) :
    Tendsto (fun S : Finset (Ideal (𝓞 K)) => (∏ q ∈ S, (1 - restrictMaximalIdeals F q)) * ∑' I, F I) atTop (𝓝 1) := by
  classical
  simp only [prod_one_sub_mul_tsum_eq_tsum_restrictCoprimeIdeals F hm hs]
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := restrictCoprimeIdeals F) (g := fun I => if I = ⊤ then (1 : ℂ) else 0) hs ?_
    (Eventually.of_forall (norm_restrictCoprimeIdeals_le F))
  · simpa using this
  · intro I
    by_cases c : I = ⊤
    · subst c
      have : ∀ S, restrictCoprimeIdeals F S ⊤ = 1 := fun S => by
        unfold restrictCoprimeIdeals
        rw [if_pos fun p _ hp e => hp.ne_top (top_le_iff.1 e), h1]
      simp [this]
    · obtain ⟨p, hp, hl⟩ := Ideal.exists_le_maximal I c
      rw [if_neg c]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop {p}] with S hS
      unfold restrictCoprimeIdeals
      rw [if_neg fun a => a p (hS (Finset.mem_singleton_self p)) hp hl]

private theorem hasSum_log_norm_eulerFactor (F : Ideal (𝓞 K) → ℂ) (hm : ∀ I J, F (I * J) = F I * F J) (h1 : F ⊤ = 1) (hs : Summable fun I => ‖F I‖)
    (hq : ∀ q, 1 - restrictMaximalIdeals F q ≠ 0) : ∑' I, F I ≠ 0 ∧ HasSum (fun q => Real.log ‖1 - restrictMaximalIdeals F q‖) (- Real.log ‖∑' I, F I‖) := by
  have L := tendsto_eulerProduct_mul_tsum_nhds_one F hm h1 hs
  have h0 : ∑' I, F I ≠ 0 := fun e => by
    simp only [e, mul_zero] at L
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds L)
  refine ⟨h0, ?_⟩
  have L2 := (L.norm.log (by simp)).sub_const (Real.log ‖∑' I, F I‖)
  simp only [norm_one, Real.log_one, zero_sub] at L2
  refine L2.congr fun S => ?_
  rw [norm_mul, norm_prod, Real.log_mul (Finset.prod_ne_zero_iff.2 fun q _ => norm_ne_zero_iff.2 (hq q)) (norm_ne_zero_iff.2 h0),
    Real.log_prod fun q _ => norm_ne_zero_iff.2 (hq q), add_sub_cancel_right]

private theorem abs_re_add_log_norm_one_sub_le {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : |z.re + Real.log ‖1 - z‖| ≤ ‖z‖ ^ 2 := by
  have a := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  have b := (Complex.abs_re_le_norm _).trans a
  rw [Complex.sub_re, Complex.log_re, Complex.neg_re, norm_neg, ← sub_eq_add_neg, sub_neg_eq_add, add_comm] at b
  refine b.trans ?_
  have c : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  nlinarith [sq_nonneg ‖z‖]

private theorem two_le_absNorm_of_isMaximal {q : Ideal (𝓞 K)} (h : q.IsMaximal) : (2 : ℝ) ≤ Ideal.absNorm q := by
  have a : Ideal.absNorm q ≠ 0 := fun e => ringOfIntegers_ne_bot_of_isMaximal h (Ideal.absNorm_eq_zero_iff.1 e)
  have b : Ideal.absNorm q ≠ 1 := fun e => h.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  have : 2 ≤ Ideal.absNorm q := by omega
  exact_mod_cast this
end

theorem euler_product_estimate_of_dedekind_zeta_pole : DedekindZetaPoleEstimate → EulerProductEstimate := by
  classical
  intro hZ K _ _ m d hm
  obtain ⟨c, C, -, hZ⟩ := hZ K
  have hm' : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by simpa using hm
  set T := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(m : 𝓞 K)})).toFinset with hT
  have sb : Summable fun q : Ideal (𝓞 K) => (Ideal.absNorm q : ℝ) ^ (-(3 / 2 : ℝ)) + if q ∈ T then 1 else 0 :=
    (hZ _ (by norm_num) (by norm_num)).1.add (summable_of_ne_finset_zero (s := T) fun q hq => if_neg hq)
  refine ⟨∑' q : Ideal (𝓞 K), ((Ideal.absNorm q : ℝ) ^ (-(3 / 2 : ℝ)) + if q ∈ T then 1 else 0), fun s h1 h2 => ?_⟩
  have hs := (hZ s h1 h2).1
  set F : Ideal (𝓞 K) → ℂ := fun I => if IsNonzeroCoprimeIdeal m I then ((om d I : Circle) : ℂ) * ((Ideal.absNorm I : ℝ) ^ (-s) : ℝ) else 0 with hF
  have pos : ∀ (I : Ideal (𝓞 K)) (t : ℝ), 0 ≤ (Ideal.absNorm I : ℝ) ^ t := fun I t => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have nF : ∀ I, ‖F I‖ ≤ (Ideal.absNorm I : ℝ) ^ (-s) := fun I => by
    simp only [hF]
    split_ifs
    · rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg (pos _ _)]
    · simpa using pos I _
  have half : ∀ q : Ideal (𝓞 K), q.IsMaximal → (Ideal.absNorm q : ℝ) ^ (-s) ≤ 1 / 2 := fun q hq => by
    have a := two_le_absNorm_of_isMaximal hq
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (show -s ≤ -1 by linarith)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) a
  have nE : ∀ q, ‖restrictMaximalIdeals F q‖ ≤ 1 / 2 := fun q => by
    unfold restrictMaximalIdeals
    split_ifs with h
    · exact (nF q).trans (half q h)
    · simp
  have mF : ∀ I J, F (I * J) = F I * F J := fun I J => by
    simp only [hF, idealCoprime_mul_iff]
    by_cases a : IsNonzeroCoprimeIdeal m I
    · by_cases b : IsNonzeroCoprimeIdeal m J
      · rw [if_pos ⟨a, b⟩, if_pos a, if_pos b, idealExtension_mul₂ d a.1 b.1, map_mul, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        push_cast
        ring
      · simp [b]
    · simp [a]
  have tF : F ⊤ = 1 := by simp [hF, idealCoprime_top, idealExtension_top₂]
  obtain ⟨l0, l1⟩ := hasSum_log_norm_eulerFactor F mF tF (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) nF hs) fun q e => by
    have := nE q
    rw [← sub_eq_zero.1 e] at this
    norm_num at this
  have re1 : ∀ q, |(d q : ℂ).re| ≤ 1 := fun q => (Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le
  have nP : ∀ q : Ideal (𝓞 K), |(d q : ℂ).re * (Ideal.absNorm q : ℝ) ^ (-s)| ≤ (Ideal.absNorm q : ℝ) ^ (-s) := fun q => by
    rw [abs_mul, abs_of_nonneg (pos _ _)]
    exact mul_le_of_le_one_left (pos _ _) (re1 q)
  have sP : Summable fun q : Ideal (𝓞 K) => if q.IsMaximal then (d q : ℂ).re * (Ideal.absNorm q : ℝ) ^ (-s) else 0 :=
    Summable.of_norm_bounded hs fun q => by
      split_ifs
      · exact nP q
      · simpa using pos q _
  refine ⟨l0, ?_⟩
  have key := tsum_of_norm_bounded (f := fun q : Ideal (𝓞 K) =>
    (if q.IsMaximal then (d q : ℂ).re * (Ideal.absNorm q : ℝ) ^ (-s) else 0) + Real.log ‖1 - restrictMaximalIdeals F q‖) sb.hasSum fun q => by
    have p0 := pos q (-(3 / 2 : ℝ))
    have p1 : (0 : ℝ) ≤ if q ∈ T then 1 else 0 := by split_ifs <;> norm_num
    rw [Real.norm_eq_abs]
    by_cases h : q.IsMaximal
    · have e1 : restrictMaximalIdeals F q = F q := if_pos h
      rw [if_pos h, e1]
      by_cases a : IsNonzeroCoprimeIdeal m q
      · have e2 : (F q).re = (d q : ℂ).re * (Ideal.absNorm q : ℝ) ^ (-s) := by
          simp only [hF]
          rw [if_pos a, om_of_isMaximal d h, Complex.re_mul_ofReal]
        rw [← e2]
        refine (abs_re_add_log_norm_one_sub_le (e1 ▸ nE q)).trans (le_trans ?_ (le_add_of_nonneg_right p1))
        refine (pow_le_pow_left₀ (norm_nonneg _) (nF q) 2).trans ?_
        have b := two_le_absNorm_of_isMaximal h
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      · have e2 : F q = 0 := if_neg a
        have e3 : q ∈ T := Multiset.mem_toFinset.2 ((mem_normalizedFactors_iff_isMaximal_and_le hm').2 ⟨h, (Ideal.span_singleton_le_iff_mem _).2 (by
          by_contra b
          exact a ((idealCoprime_iff_notMem_of_isMaximal h).2 b))⟩)
        rw [e2, if_pos e3, sub_zero, norm_one, Real.log_one, add_zero]
        linarith [nP q, half q h]
    · have e1 : restrictMaximalIdeals F q = 0 := if_neg h
      rw [if_neg h, e1, sub_zero, norm_one, Real.log_one, add_zero, abs_zero]
      linarith
  rw [(sP.hasSum.add l1).tsum_eq, ← sub_eq_add_neg] at key
  exact key
end ProPGrothendieck.MeasureValuedCocycles
