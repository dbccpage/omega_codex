import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.HadamardThreeCircles

open NumberField Filter Complex RamanujanSelberg Topology Metric
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Cyclic.Poly
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem q1 (v : Pl ℚ) : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds ℚ).1 v)
theorem Q1 (n : PlaceExponentPair ℚ) : 1 < Qp n := one_lt_pow₀ (q1 _) n.2.ne_zero
theorem pw {x : ℝ} (h : 1 < x) (s : ℂ) : (x : ℂ) ^ (-s) = cexp (-(Real.log x * s)) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (by linarith)), ← ofReal_log (by linarith), mul_neg]
theorem indep {p : Pl ℚ} {n : PlaceExponentPair ℚ} (h : cexp (-(Real.log (Qp n) * (2 * Real.pi * I / Real.log (q p)))) = 1) : n.1 = p := by
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 (inv_eq_one.1 (Complex.exp_neg _ ▸ h))
  have l := Real.log_pos (q1 p)
  have l0 := ofReal_ne_zero.2 l.ne'
  have : (Real.log (Qp n) : ℂ) = m * Real.log (q p) := by have := ofReal_ne_zero.2 Real.pi_ne_zero; field_simp at hm; rw [hm, mul_comm]
  have e : Real.log (Qp n) = m * Real.log (q p) := by exact_mod_cast this
  lift m to ℕ using by have := (mul_pos_iff_of_pos_right l).1 (e ▸ Real.log_pos (Q1 n)); exact_mod_cast this.le
  rw [Int.cast_natCast, ← Real.log_pow] at e
  have e := Real.log_injOn_pos (one_pos.trans (Q1 n)) (pow_pos (one_pos.trans (q1 p)) m) e
  obtain ⟨f, hf⟩ := rational_places_aux_one
  obtain ⟨v, j⟩ := n
  obtain ⟨v, rfl⟩ := f.surjective v
  obtain ⟨p, rfl⟩ := f.surjective p
  simp only [Qp, q, (hf _).1] at e
  have e : (v : ℕ) ^ (j : ℕ) = (p : ℕ) ^ m := by exact_mod_cast e
  exact congrArg f (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.2 p.2).1 (v.2.dvd_of_dvd_pow (e ▸ dvd_pow_self _ j.ne_zero))))

theorem loc {B : Sys ℚ} {p : Pl ℚ} {Z : Finset ℂ} {s : ℂ} (hZ : (B p).toFinset ⊆ Z) (h : ∀ z ∈ Z, ‖z * qs p s‖ < 1) :
    HasSum (fun n : PlaceExponentPair ℚ => (∏ w ∈ Z, (1 - w * qs p s)) * if n.1 = p then lw ∅ (ps 1 B) n * (Qp n : ℂ) ^ (-s) else 0)
      (∑ z ∈ Z, (B p).count z * (Real.log (q p) * (z * qs p s) * ∏ w ∈ Z.erase z, (1 - w * qs p s))) := by
  refine (Function.Injective.hasSum_iff (g := fun j : ℕ => ((p, j.succPNat) : PlaceExponentPair ℚ)) (fun _ _ e => Nat.succPNat_injective (Prod.ext_iff.1 e).2) fun n hn => ?_).1 ?_
  · rw [ite_eq_right fun e => hn ⟨n.2.natPred, by simp [← e]⟩, mul_zero]
  convert hasSum_sum fun z hz => (hasSum_geometric_of_norm_lt_one (h z hz)).mul_left ((B p).count z * (Real.log (q p) * (z * qs p s) * ∏ w ∈ Z, (1 - w * qs p s))) using 2 with j z hz
  · have : ((Qp (p, j.succPNat) : ℝ) : ℂ) ^ (-s) = qs p s ^ (j + 1) := by
      rw [pw (Q1 _), qs, pw (q1 _), ← Complex.exp_nat_mul, Qp, Real.log_pow]; congr 1; simp; ring
    simp only [Function.comp, ite_true, lw, ps, this, Finset.notMem_empty, ite_false, Finset.sum_multiset_map_count]
    rw [Finset.sum_subset hZ fun z _ hz => by rw [Multiset.count_eq_zero.2 (by simpa using hz), zero_smul], Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by simp; ring
  · have : 1 - z * qs p s ≠ 0 := fun c => by simpa [← sub_eq_zero.1 c] using h z hz
    rw [← Finset.mul_prod_erase Z _ hz]; field_simp

end GeneralLinearForms.Cyclic.Poly

namespace GeneralLinearForms.Cyclic
open GeneralLinearForms.Cyclic.Poly GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem s_poly : St_poly := by
  intro D B B' L L' h h' i i'
  refine funext fun p => Multiset.ext' fun z₀ => ?_
  set Z := (B p + B' p).toFinset
  by_cases hz : z₀ ∉ Z
  · simp only [Z, Multiset.mem_toFinset, Multiset.mem_add, not_or, ← Multiset.count_eq_zero] at hz; rw [hz.1, hz.2]
  rw [not_not] at hz
  have sm : ∀ {B L}, IsStandard D B L → Small ∅ D B := fun h v _ => ⟨(h.roots v).1, fun z hz => by
    have := ((h.roots v).2 z hz).2; have := q1 v; by_contra c; nlinarith⟩
  have rt : ∀ z ∈ Z, z ≠ 0 ∧ ‖z‖ ≤ q p := fun z hz => (Multiset.mem_add.1 (Multiset.mem_toFinset.1 hz)).elim
    (fun m => ⟨((h.roots p).2 z m).1, (sm h p (by simp)).2 z m⟩) fun m => ⟨((h'.roots p).2 z m).1, (sm h' p (by simp)).2 z m⟩
  obtain ⟨C₀, eu⟩ := s_EulerProductPoles_St_eul ℚ D
  have e := (eu _ _ _ (sm h) h.euler.2).1
  have e' := (eu _ _ _ (sm h') h'.euler.2).1
  clear eu sm
  have q1 := q1 p
  have l := Real.log_pos q1
  have l0 := ofReal_ne_zero.2 l.ne'
  set a : ℂ := 2 * Real.pi * I / Real.log (q p) with ha
  have ea : a = (2 * Real.pi / Real.log (q p) : ℝ) * I := by rw [ha, ofReal_div]; push_cast; ring
  have a0 : a.re = 0 := by rw [ea, re_ofReal_mul]; simp
  have a1 : 0 < a.im := by rw [ea, im_ofReal_mul, I_im, mul_one]; have := Real.pi_pos; positivity
  have per : ∀ s (m : ℕ), qs p (s + m * a) = qs p s := fun s m => by
    rw [qs, qs, pw q1, pw q1]; exact exp_eq_exp_iff_exists_int.2 ⟨-m, by rw [ha]; push_cast; field_simp; ring⟩
  have per1 : ∀ s, qs p (s + a) = qs p s := fun s => by simpa using per s 1
  have nq : ∀ s, ‖qs p s‖ = q p ^ (-s.re) := fun s => norm_cpow_eq_rpow_re_of_pos (by linarith) _
  set s₁ := Complex.log z₀ / Real.log (q p) with hs
  set u := |s₁.re| + 3
  have u0 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  set R := |s₁.re| + Real.exp u + Real.exp (2 * u) + 1
  obtain ⟨g, C, Y, d, hg⟩ := logDeriv_quotient_bounded i i' h'.euler.1 R
  obtain ⟨m, hm⟩ := exists_lt_nsmul a1 (Y + Real.exp (2 * u) - s₁.im)
  set E := fun X : ℂ => ∏ w ∈ Z, (1 - w * X)
  set N := fun X : ℂ => ∑ z ∈ Z, ((B' p).count z - (B p).count z : ℂ) * (Real.log (q p) * (z * X) * ∏ w ∈ Z.erase z, (1 - w * X))
  have dE : Differentiable ℂ E := by fun_prop
  have dN : Differentiable ℂ N := by fun_prop
  have dq : Differentiable ℂ (qs p) := by rw [show qs p = _ from funext (pw q1)]; fun_prop
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) (q p ^ R)).exists_bound_of_continuousOn (dE.prodMk dN).continuous.continuousOn
  have hK : ∀ s : ℂ, |s.re| < R → ‖E (qs p s)‖ ≤ K ∧ ‖N (qs p s)‖ ≤ K := fun s hs => norm_prod_le_iff.1
    (hK _ (mem_closedBall_zero_iff.2 ((nq s).trans_le (Real.rpow_le_rpow_of_exponent_le q1.le (by linarith [abs_lt.1 hs])))))
  set c := fun (s : ℂ) (n : PlaceExponentPair ℚ) => lw ∅ (ps 1 B') n * (Qp n : ℂ) ^ (-s) - lw ∅ (ps 1 B) n * (Qp n : ℂ) ^ (-s)
  have hc : ∀ s : ℂ, 2 < s.re → HasSum (c s) (logDeriv L s - logDeriv L' s) := fun s hs => by rw [← neg_sub_neg]; exact (e' s hs).2.2.sub (e s hs).2.2
  have := key (g := fun s => E (qs p s) * g s - N (qs p s)) (a := a) (t := fun n s => E (qs p s) * if n.1 = p then 0 else c s n)
    (ω := fun n => if n.1 = p then -1 else cexp (-(Real.log (Qp n) * a))) (b := fun n => K * ‖c 3 n‖) (U := {s | |s.re| < R ∧ Y < s.im}) (C := K * C + K) (u := u)
    (s₀ := s₁ + m * a) (x := -N z₀⁻¹) (V := {s | qs p s = z₀⁻¹}) ((isOpen_lt continuous_re.abs continuous_const).inter (isOpen_lt continuous_const continuous_im)) a0
    (fun s hs => ⟨by simpa [a0] using hs.1, by simpa using lt_add_of_lt_of_pos hs.2 a1⟩)
    (((dE.comp dq).differentiableOn.mul d).sub (dN.comp dq).differentiableOn)
    (fun s hs => (norm_sub_le _ _).trans (add_le_add (norm_mul_le_of_le (hK s hs.1).1 (hg s hs.1 hs.2).1) (hK s hs.1).2))
    (fun n s => ?_) (fun n => ?_) ((hc 3 (by norm_num)).summable.norm.mul_left K) (fun s hs h3 => ⟨?_, fun n => norm_mul_le_of_le (hK s hs.1).1 ?_⟩)
    (fun s hs => ⟨(per1 s).trans hs, ?_⟩) ((per _ _).trans ?_) (by positivity) (by simp only [add_re, mul_re, a0, natCast_im]; linarith [neg_abs_le s₁.re]) fun s hs => ?_
  · have z0 := (rt _ hz).1
    simp only [N, neg_eq_zero] at this
    rw [Finset.sum_eq_single z₀ (fun z _ ne => by rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne.symm, hz⟩) (by simp [z0])]; simp) (absurd hz)] at this
    have := (mul_eq_zero.1 this).resolve_right (mul_ne_zero (by simpa [z0] using l0) (Finset.prod_ne_zero_iff.2 fun w hw c =>
      (Finset.mem_erase.1 hw).1 ((mul_inv_eq_one₀ z0).1 (sub_eq_zero.1 c).symm)))
    exact_mod_cast (sub_eq_zero.1 this).symm
  · simp only [per1, c, pw (Q1 n)]; simp only [mul_add, neg_add, Complex.exp_add]; split_ifs <;> ring
  · split_ifs with hn
    · norm_num
    · exact ⟨by rw [norm_exp, neg_re, re_ofReal_mul, a0]; simp, fun c => hn (indep c)⟩
  · have lt : ∀ z ∈ Z, ‖z * qs p s‖ < 1 := fun z hz => by
      have : q p ^ (-s.re) < (q p)⁻¹ := Real.rpow_neg_one (q p) ▸ Real.rpow_lt_rpow_of_exponent_lt q1 (by linarith)
      exact (norm_mul_le_of_le (rt z hz).2 (nq s).le).trans_lt ((mul_lt_mul_of_pos_left this (by linarith)).trans_eq (mul_inv_cancel₀ (by linarith)))
    rw [(hg s hs.1 hs.2).2 (e s (by linarith)).1]
    convert ((hc s (by linarith)).mul_left (E (qs p s))).sub ((loc (B := B') (by simp [Z]) lt).sub (loc (B := B) (by simp [Z]) lt)) using 2 with n
    · simp only [c, E]; split_ifs <;> ring
    · simp only [N, sub_mul, Finset.sum_sub_distrib]
  · split_ifs
    · simp
    · have := Q1 n
      simp only [c, ← sub_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos (one_pos.trans this)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le this.le (by simpa using h3)) (norm_nonneg _)
  · rw [show qs p s = _ from hs, show E z₀⁻¹ = 0 from Finset.prod_eq_zero hz (by simp [(rt _ hz).1])]; simp
  · rw [qs, pw q1, hs, mul_div_cancel₀ _ l0, Complex.exp_neg, Complex.exp_log (rt _ hz).1]
  · have h1 := abs_le.1 ((abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hs))
    have h2 := abs_le.1 ((abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hs))
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, a0, natCast_im, natCast_re, ofReal_re, ofReal_im, nsmul_eq_mul] at h1 h2 hm
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, neg_abs_le s₁.re, le_abs_self s₁.re, Real.exp_pos u]

end GeneralLinearForms.Cyclic
