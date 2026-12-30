import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.RemovableSingularities

open Filter Complex Topology Set RamanujanSelberg Polynomial
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Cyclic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top
namespace Strip
variable {D : ℕ} {B B' : Sys ℚ} {L L' : ℂ → ℂ}

theorem eul_le {X : ℂ} {t : ℝ} (t1 : t < 1) (a : Multiset ℂ) (h : ∀ z ∈ a, ‖z * X‖ ≤ t) :
    eulerFactorPolynomial a X ≠ 0 ∧ ‖eulerFactorPolynomial a X‖ ≤ Real.exp (a.card * t) := by
  induction a using Multiset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | cons z a ih =>
    obtain ⟨i, j⟩ := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    have hz := h z (Multiset.mem_cons_self z a)
    have e : eulerFactorPolynomial (z ::ₘ a) X = eulerFactorPolynomial a X * (1 - z * X) := by simp [eulerFactorPolynomial, mul_comm]
    rw [e, Multiset.card_cons, Nat.cast_succ, add_one_mul, Real.exp_add]
    refine ⟨mul_ne_zero i (sub_ne_zero.2 fun o => by rw [← o, norm_one] at hz; linarith), norm_mul_le_of_le j ?_⟩
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [Real.add_one_le_exp t])

theorem low (h : IsStandard D B L) : ∃ c > 0, ∀ s : ℂ, 3 ≤ s.re → c ≤ ‖L s‖ := by
  have h2 : Summable fun v : Pl ℚ => -((D : ℝ) * q v ^ (-2 : ℝ)) := (Summable.mul_left (D : ℝ) (number_field_places_second_quadratic_statement ℚ 2 one_lt_two)).neg
  have hs := (h2.comp_injective (Subtype.val_injective (p := fun v => v ∉ (∅ : Finset (Pl ℚ))))).hasSum.rexp
  refine ⟨_, Real.exp_pos _, fun s x => le_of_tendsto_of_tendsto' hs (h.euler.2 s (by linarith)).norm fun t =>
    Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun v _ => ?_⟩
  have q1 : 1 < q v.1 := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds ℚ).1 v)
  have q0 := one_pos.trans q1
  obtain ⟨i, j⟩ := eul_le (X := qs v.1 s) (Real.rpow_lt_one_of_one_lt_of_neg q1 (show (-2 : ℝ) < 0 by norm_num)) (B v) fun z hz => by
    have := ((h.roots v).2 z hz).2
    calc _ ≤ q v.1 ^ (1 : ℝ) * q v.1 ^ (-s.re) := by
          refine norm_mul_le_of_le ?_ (norm_cpow_eq_rpow_re_of_pos q0 _).le
          rw [Real.rpow_one]; nlinarith
      _ ≤ _ := by rw [← Real.rpow_add q0]; exact Real.rpow_le_rpow_of_exponent_le q1.le (by linarith)
  simp only [Function.comp, norm_inv, Real.exp_neg]
  refine inv_anti₀ (norm_pos_iff.2 i) (j.trans ?_)
  have := (h.roots v).1
  gcongr

theorem poly {P Q : ℂ[X]} (Q0 : Q ≠ 0) (h : P.natDegree ≤ Q.natDegree) :
    ∃ A Y : ℝ, ∀ s : ℂ, Y ≤ s.im → Bd (fun w => P.eval w / Q.eval w) s A := by
  obtain ⟨A, hA⟩ := (isBigO_cobounded_of_degree_le (P := P) (Q := Q) (degree_eq_natDegree Q0 ▸ degree_le_of_natDegree_le h)).bound
  obtain ⟨A', hA'⟩ := (isBigO_cobounded_of_degree_le (P := 1) (Q := Q) (degree_one_le.trans (zero_le_degree_iff.2 Q0))).bound
  have := hA.and hA'
  rw [← comap_norm_atTop, eventually_comap, eventually_atTop] at this
  obtain ⟨Y, hY⟩ := this
  refine ⟨A, Y, fun s y => ?_⟩
  obtain ⟨a, b⟩ := hY _ (y.trans (im_le_norm s)) s rfl
  have n : Q.eval s ≠ 0 := fun e => by norm_num [e] at b
  exact bd_of ((P.differentiable.analyticAt s).div (Q.differentiable.analyticAt s) n) (by rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 n)])

def gm (L : ℂ → ℂ) : ℂ → ℂ := L / rf L
theorem rf_gm_eq_inv (s : ℂ) : rf (gm L) s = (gm L s)⁻¹ := by simp [gm, rf]
theorem gm_line {s : ℂ} (x : s.re = 1 / 2) : ‖gm L s‖ = ‖L s‖ / ‖L s‖ := by
  have : conj (1 - s) = s := by apply Complex.ext <;> simp [x]; norm_num
  simp only [gm, rf, this, Pi.div_apply, norm_div, RCLike.norm_conj]

theorem key (h : IsStandard D B L) : HasIsolatedZeros L ∧ ∃ P : ℂ[X], P ≠ 0 ∧ P.natDegree = 2 * D ∧ (∀ s, ∀ᶠ w in 𝓝[≠] s, gm L (w + -2) = P.eval w * gm L w) ∧
    ∀ R : ℝ, ∃ (C Y : ℝ) (N : ℕ), ∀ s : ℂ, |s.re| ≤ R → Y ≤ s.im → Bd (gm L) s (C * (1 + |s.im|) ^ N) := by
  obtain ⟨c, c0, hc⟩ := low h
  have z : HasIsolatedZeros L := nz h.euler.1 (norm_pos_iff.1 (c0.trans_le (hc 3 (by simp))))
  obtain ⟨P, P0, Pd, hP⟩ := h.shift
  have e (s : ℂ) : ∀ᶠ w in 𝓝[≠] s, gm L (w + -2) = P.eval w * gm L w := by
    filter_upwards [z.rf s, z.rf.add (-2) s] with w a b
    have := hP w
    rw [show 3 - w = 1 - (w + -2) by ring, sub_eq_add_neg w] at this
    simp only [gm, Pi.div_apply]
    rw [← mul_div_assoc, div_eq_div_iff b a]; exact this
  refine ⟨z, P, P0, Pd, e, fun R => ?_⟩
  obtain ⟨b, hb⟩ := h.growth
  obtain ⟨j, hj⟩ := exists_nat_ge (max (R - b) (R + 2))
  obtain ⟨C, N, hC⟩ := hb (-R - 2 * j)
  obtain ⟨A, Y, hA⟩ := poly (P := 1) P0 (by simp)
  obtain ⟨p, hp⟩ : ∃ p, P.eval p ≠ 0 := not_forall.1 fun a => P0 (Polynomial.funext (by simpa using a))
  refine ⟨A ^ j * C / c, Y, N, fun s x y => (iter (d := -2) (A := A) (Y := Y) (fun s c y t => ((hA s y).mul t.add).congr ?_) j s
    (C * (1 + |s.im|) ^ N / c) y ?_).mono (le_of_eq (by ring))⟩
  · filter_upwards [e s, nz P.differentiable hp s] with w a b
    simp [a, b]
  rw [max_le_iff] at hj
  rw [abs_le] at x
  have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have a := hC (s + j * (-2 : ℝ)) (by constructor <;> simp <;> linarith)
  have d : c ≤ ‖rf L (s + j * (-2 : ℝ))‖ := (hc _ (by simp; linarith)).trans_eq (RCLike.norm_conj _).symm
  refine bd_of ((h.euler.1.analyticAt _).div (analyticAt_rf (h.euler.1.analyticAt _)) (norm_pos_iff.1 (c0.trans_le d))) ?_
  rw [show (s + j * (-2 : ℝ)).im = s.im by simp] at a
  exact (norm_div _ _).trans_le (div_le_div₀ ((norm_nonneg _).trans a) a c0 d)

theorem quot (h : IsStandard D B L) (h' : IsStandard D B' L') (R : ℝ) :
    ∃ M Y : ℝ, ∀ s : ℂ, |s.re| < R → s.re ≤ 1 / 2 → Y < s.im → Bd (gm L * rf (gm L')) s M := by
  obtain ⟨-, P, -, Pd, e, g⟩ := key h
  obtain ⟨-, P', P0, Pd', e', g'⟩ := key h'
  obtain ⟨j, hj⟩ := exists_nat_ge (max 1 R)
  rw [max_le_iff] at hj
  obtain ⟨C, Y, N, hC⟩ := g (2 * j + 1)
  obtain ⟨C', Y', N', hC'⟩ := g' (2 * j + 1)
  obtain ⟨A, Y'', hA⟩ := poly P0 (Pd.trans Pd'.symm).le
  have a (s : ℂ) (x : s.re ∈ Icc (1 / 2 - 2 * j : ℝ) (1 / 2)) (y : max (max 0 Y) (max Y' Y'') ≤ s.im) :
      Bd (gm L * rf (gm L')) s (C * C' * (1 + s.im) ^ (N + N')) := by
    simp only [max_le_iff] at y
    refine ((hC s (abs_le.2 ⟨by linarith [x.1], by linarith [x.2]⟩) y.1.2).mul (hC' _ (abs_le.2 ?_) (by simpa using y.2.1)).rf).mono (le_of_eq ?_)
    · constructor <;> simp <;> linarith [x.1, x.2]
    · simp [abs_of_nonneg y.1.1]; ring
  have b (s : ℂ) (x : s.re = 1 / 2) (y : max (max 0 Y) (max Y' Y'') ≤ s.im) : Bd (gm L * rf (gm L')) s 1 :=
    (a s ⟨by linarith, x.le⟩ y).line fun w hw => by
      rw [Pi.mul_apply, rf_gm_eq_inv, norm_mul, norm_inv, gm_line (hw.trans x), gm_line (hw.trans x), inv_div]
      exact (mul_le_of_le_one_left (by positivity) (div_self_le_one _)).trans (div_self_le_one _)
  obtain ⟨M, hM⟩ := half (M := max (A ^ j * 1) 1) (by linarith) (by simp) a fun s x y => x.elim (fun x => Bd.mono
    (iter (d := 2) (Y := Y'') (fun s c y t => ((hA _ (by simpa using y)).mul t).add.congr (by
      filter_upwards [(tend_add 2 s).eventually (e _), (tend_add 2 s).eventually (e' _)] with w u u'
      rw [add_neg_cancel_right] at u u'
      simp only [Pi.mul_apply, rf_gm_eq_inv, ofReal_ofNat]
      rw [u, u']; ring)) j s 1 (le_of_max_le_right (le_of_max_le_right y)) (b _ (by simp [x]; ring) (by simpa using y))) (le_max_left _ _))
    fun x => (b s x y).mono (le_max_right _ _)
  exact ⟨M, _, fun s x x' y => hM s ⟨by linarith [(abs_lt.1 x).1], x'⟩ y⟩

theorem ord {s : ℂ} (h : AnalyticAt ℂ L s) (h' : AnalyticAt ℂ L' s) (z : HasIsolatedZeros L') (e : analyticOrderAt L s = analyticOrderAt L' s) :
    ∃ c, Bd (L / L') s c := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 fun t : analyticOrderAt L' s = ⊤ =>
    (((analyticOrderAt_eq_top.1 t).filter_mono nhdsWithin_le_nhds).and (z s)).exists.elim fun _ a => a.2 a.1
  obtain ⟨g, a, -, b⟩ := h.analyticOrderAt_eq_natCast.1 (e.trans hn.symm)
  obtain ⟨g', a', n', b'⟩ := h'.analyticOrderAt_eq_natCast.1 hn.symm
  refine ⟨_, g / g', a.div a' n', ?_, le_rfl⟩
  filter_upwards [b.filter_mono nhdsWithin_le_nhds, b'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w u u' hw
  rw [Pi.div_apply, u, u']
  exact mul_div_mul_left _ _ (pow_ne_zero n (sub_ne_zero.2 hw))
end Strip
open Strip

theorem s_strip : St_strip := by
  rintro D B B' L L' h h' ⟨⟨F, C, N, hF, hC⟩, o⟩ R
  have z := (key h).1
  have z' := (key h').1
  obtain ⟨Y, hY⟩ := (eventually_cofinite.1 o).bddAbove
  obtain ⟨M, Y', hM⟩ := quot h h' (R + 2)
  have r (s : ℂ) (x : 1 / 2 < s.re) : Bd (L / L') s (|C| * (1 + |s.re - 1 / 2|⁻¹) ^ N) := by
    have u : {s : ℂ | 1 / 2 < s.re} ∈ 𝓝 s := (isOpen_lt continuous_const continuous_re).mem_nhds x
    refine ⟨F, hF.analyticAt u, ?_, (hC s x).2.trans ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds u, z' s] with w a b using (div_eq_iff b).2 (hC w a).1
    · have := sub_pos.2 x
      rw [abs_of_pos this]; gcongr; exact le_abs_self C
  have a (s : ℂ) (x : |s.re| < R) (y : max Y Y' + 1 < s.im) : Bd (L / L') s (max M 1 * |C| * 4 ^ (N + 1)) := by
    refine disc (fun s x y => ord (h.euler.1.analyticAt s) (h'.euler.1.analyticAt s) z' ?_) (fun s x x' y => ?_)
      ((abs_nonneg _).trans x.le) (by positivity) x y
    · have : s = 1 / 2 + s.im * I := by apply Complex.ext <;> simp [x]
      rw [this]
      exact by_contra fun n => (lt_of_le_of_lt (le_max_left _ _) y).not_ge (hY n)
    rw [mul_assoc]
    rcases x'.lt_or_gt with l | l
    · have := r (conj (1 - s)) (by simp; linarith)
      rw [show (conj (1 - s)).re - 1 / 2 = -(s.re - 1 / 2) by simp; ring, abs_neg] at this
      refine (((hM s x l.le (lt_of_le_of_lt (le_max_right _ _) y)).mono (le_max_left _ _)).mul this.rf).congr ?_
      filter_upwards [z.rf s, z'.rf s, z' s] with w a b d
      have : rf (L / L') w = rf L w / rf L' w := by simp [rf]
      simp only [Pi.mul_apply, rf_gm_eq_inv, this]
      simp only [gm, Pi.div_apply]
      field_simp
    · exact (r s l).mono (le_mul_of_one_le_left (r s l).nonneg (le_max_right _ _))
  refine ⟨ex (L / L'), _, _, fun s x => (a s x.1 x.2).ex.1.differentiableAt.differentiableWithinAt, fun s x y => ⟨?_, (a s x y).ex.2.2⟩⟩
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] s) ((h.euler.1 s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((a s x y).ex.1.continuousAt.tendsto.mul (h'.euler.1 s).continuousAt.tendsto).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [(a s x y).ex.2.1, z' s] with w u v using (div_eq_iff v).1 u
end GeneralLinearForms.Cyclic
