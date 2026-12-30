import Gln.GaussianModel.Arakelov.Currents.AffineChart
import Gln.GaussianModel.Arakelov.Currents.ComplexHessian
import Gln.GaussianModel.Arakelov.Currents.RankOneAffineMinors

noncomputable section
namespace Arakelov.Locus
open Filter Finset Real Topology Analysis Current Matrix
variable {σ ι A R : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] {Y : Locus σ ι A}
  {D E : MetrisedLineBundle σ ι} {x : Y.sphere} {u w f : (σ → ℂ) → ℝ} {t : ℚ}

variable (x R) in
structure Local where
  T : MetrisedLineBundle σ ι → R
  add {D E : MetrisedLineBundle σ ι} : D ∈ Y.bounded → E ∈ Y.bounded → T (D + E) = T D * T E
  covers {n V} {E : MetrisedLineBundle σ ι} : E ∈ Y.bounded → n ≤ Fintype.card σ + 2 → V ∈ 𝓝 x → Y.Covers (fun _ : Fin n => E) V → (T E - 1) ^ n = 0
  φ : R →ₗ[ℂ] ℂ
  faithful {a} : (∀ b, φ (a * b) = 0) → a = 0
  bounded (b) (t : ℚ) : ∃ C, ∀ E ∈ Y.ball t, ‖φ (T E * b)‖ ≤ C

theorem exists_above (m : D ∈ Y.bounded) {g : Y.sphere → ℝ} (c : Continuous g) (same : ∀ v w, Same v w → g w = g v) (h : ∀ᶠ v in 𝓝 x, g v ≤ exp (D.2 v)) :
    ∃ f, (0, f) ∈ Y.bounded ∧ 0 ≤ f ∧ (∀ᶠ v : Y.sphere in 𝓝 x, f v = 0) ∧ ∀ v, g v ≤ exp (D.2 v + f v) := by
  obtain ⟨β, s, mem, zero, one⟩ := exists_bump h
  have := continuous_bounded m
  obtain ⟨C, C0, le⟩ := (isCompact_range (f := fun v => g v * exp (-D.2 v)) (by fun_prop)).bddAbove.exists_ge 0
  refine ⟨_, Smooth.mem (s.comp (ψ := (C * ·)) fun _ => by fun_prop), fun v => mul_nonneg C0 (mem v).1, zero.mono (by simp +contextual), fun v => ?_⟩
  by_cases e : β v = 1
  · grw [e, mul_one, exp_add, ← add_one_le_exp C, ← le _ ⟨v, rfl⟩]; simp only [exp_neg]; field_simp; simp [exp_nonneg]
  · obtain ⟨w, l, s⟩ := one v e
    exact (same v w s).ge.trans (le_trans l (by simpa [s.eq m] using mul_nonneg C0 (mem v).1))

namespace Local
variable (L : Local R x)

theorem eq_zero {a b b' b'' : R} (h : ∀ n : ℕ, ∃ E ∈ Y.ball t, ∃ c : ℂ, ‖c‖ ≤ 1 ∧ n • a = L.T E * b + c • b' + b'') : a = 0 := L.faithful fun y => by
  obtain ⟨C, le⟩ := L.bounded (b * y) t
  by_contra ne
  obtain ⟨n, l⟩ := exists_lt_nsmul (norm_pos_iff.2 ne) (C + 1 * ‖L.φ (b' * y)‖ + ‖L.φ (b'' * y)‖)
  obtain ⟨E, m, c, one, e⟩ := h n
  rw [← RCLike.norm_nsmul ℂ, ← map_nsmul, ← smul_mul_assoc, e, add_mul, add_mul, mul_assoc, smul_mul_assoc, map_add, map_add, map_smul] at l
  exact l.not_ge (by grw [norm_add₃_le, le E m, norm_smul, one])

theorem isNilpotent (m : D ∈ Y.bounded) : IsNilpotent (L.T D - 1) := by
  have u : .unit ∈ Y.bounded := ⟨_, unit_mem_ball⟩
  have k {D} (m : D ∈ Y.bounded) (h : Y.Positive D) : IsNilpotent (L.T (.unit + D) - 1) := ⟨_, L.covers (add_mem u m) le_self_add univ_mem <|
    (Positive.unit.add h).covers (fun e => (add_pos_of_pos_of_nonneg one_pos (h.nonneg _)).ne' congr($e (Classical.arbitrary _))) le_rfl⟩
  obtain ⟨n, h, -⟩ := (eventually_ball m).exists
  have i := Y.bounded.smul_mem n u
  convert (Commute.all ..).isNilpotent_sub (k (add_mem i m) h) ((Commute.all (L.T D) _).isNilpotent_mul_left (k i (Positive.unit.smul n.cast_nonneg))) using 1
  rw [← add_assoc, L.add (add_mem u i) m]; ring

theorem eq_one_of_pow (m : D ∈ Y.bounded) (h : ∀ n : ℕ, ∃ E ∈ Y.ball t, L.T E = L.T D ^ n) : L.T D = 1 := by
  obtain ⟨k, z⟩ := L.isNilpotent m
  replace z := pow_eq_zero_of_le k.le_succ z
  induction k with
  | zero => simpa [sub_eq_zero] using z
  | succ k ih =>
    refine ih (L.eq_zero (b := (L.T D - 1) ^ k) (b' := 0) (b'' := -(L.T D - 1) ^ k) fun n => (h n).imp fun E e => ⟨e.1, 0, by simp, ?_⟩)
    rw [e.2, smul_zero]; clear e
    induction n with
    | zero => simp
    | succ n ih => simp only [Nat.succ_eq_add_one] at *; linear_combination L.T D * ih - n * z

theorem eq_one_of_nonneg (m : (0, f) ∈ Y.bounded) (l : ∀ v : Y.sphere, 0 ≤ f v) (h : ∀ᶠ v : Y.sphere in 𝓝 x, f v = 0) : L.T (0, f) = 1 := by
  simpa [sub_eq_zero] using L.covers (n := 1) m (by simp) h fun ε p =>
    ⟨1, one_pos, 1, fun _ => Sec.one.mono (by simpa using l), fun v (e : _ = _) => ⟨0, by simp [e, p.le]⟩⟩

theorem zero : L.T 0 = 1 := L.eq_one_of_nonneg (zero_mem Y.bounded) (by simp) (by simp)

theorem congr (a : D ∈ Y.bounded) (b : E ∈ Y.bounded) (e : D.1 = E.1) (h : ∀ᶠ v : Y.sphere in 𝓝 x, D.2 v = E.2 v) : L.T D = L.T E := by
  obtain ⟨f, m, pos, z, le⟩ := exists_above b (continuous_bounded a).rexp (fun _ _ s => by rw [s.eq a]) (h.mono (by simp +contextual))
  have i : (0, E.2 + f - D.2) ∈ Y.bounded := by convert sub_mem (add_mem b m) a using 1; ext <;> simp [e]
  have := L.add a i
  rwa [L.eq_one_of_nonneg i (fun v => by simpa using le v) ((h.and z).mono (by simp +contextual)), show D + _ = E + (0, f) by ext <;> simp [e], L.add b m,
    L.eq_one_of_nonneg m (pos ·) z, mul_one, mul_one, eq_comm] at this

def germ (a : ι → ℚ) (u : (σ → ℂ) → ℝ) : R :=
  L.T (a, Classical.epsilon fun f => (a, f) ∈ Y.bounded ∧ ∀ᶠ v : Y.sphere in 𝓝 x, f v = u (affine x v) + ∑ i, a i * log ‖ratio x v i‖)

theorem eq_germ (m : D ∈ Y.bounded) (h : ∀ᶠ v : Y.sphere in 𝓝 x, D.2 v = u (affine x v) + ∑ i, D.1 i * log ‖ratio x v i‖) : L.T D = L.germ D.1 u :=
  have k := Classical.epsilon_spec (p := fun f => (D.1, f) ∈ Y.bounded ∧ ∀ᶠ v : Y.sphere in 𝓝 x, f v = u (affine x v) + ∑ i, D.1 i * log ‖ratio x v i‖) ⟨D.2, m, h⟩
  L.congr m k.1 rfl ((h.and k.2).mono fun _ h => h.1.trans h.2.symm)

theorem germ_add (a b) (c : ContDiffAt ℝ 2 u x) (d : ContDiffAt ℝ 2 w x) : L.germ (a + b) (u + w) = L.germ a u * L.germ b w := by
  obtain ⟨f, i, h⟩ := exists_bundle x a c
  obtain ⟨g, j, k⟩ := exists_bundle x b d
  rw [← L.eq_germ i h, ← L.eq_germ j k, ← L.add i j]
  exact (L.eq_germ (add_mem i j) ((h.and k).mono fun v h => by simp [h, add_mul, sum_add_distrib]; ring)).symm

theorem eventually_germ {n} [NeZero n] (l : n ≤ 2) (F : Fin n → MvPolynomial σ ℂ) (d : ContDiffAt ℝ 2 u x) (h : ∀ᶠ z in 𝓝 x.1, √(∑ j, ‖(F j).eval z‖ ^ 2) = exp (u z)) :
    ∀ᶠ a : ι → ℕ in atTop, (L.germ (a ·) u - 1) ^ n = 0 := by
  filter_upwards [eventually_all.2 fun j => exists_homogeneous x (F j)] with a k
  choose s mem val using k
  obtain ⟨f, i, k⟩ := exists_bundle x (a ·) d
  have e : ∀ᶠ v in 𝓝 x, √(∑ j, ‖Y.ev v (s j)‖ ^ 2) = exp (f v) := by
    filter_upwards [k, eventually_ratio x, (tendsto_affine x).eventually h] with v k n h
    simp only [val _ v n, norm_mul, mul_pow, ← mul_sum, sqrt_mul (sq_nonneg _), sqrt_sq (norm_nonneg _), h]
    simp [k, exp_add, exp_sum, exp_nat_mul, exp_log, n, mul_comm (exp _)]
  obtain ⟨g, m, pos, z, le⟩ := exists_above i (g := fun v => √(∑ j, ‖Y.ev v (s j)‖ ^ 2)) (by fun_prop) (fun _ _ h => by simp only [h.norm_ev (mem _)]) (e.mono fun _ => Eq.le)
  rw [← L.eq_germ i k, ← mul_one (L.T _)]
  nth_rw 1 [← L.eq_one_of_nonneg m (pos ·) z, ← L.add i m]
  exact L.covers (add_mem i m) (le_add_left l) ((e.and z).mono (by simp +contextual)) (covers_of_sum (by simpa using mem) le)

theorem germ_eq (a) (d : ContDiffAt ℝ 2 u x) : L.germ a u = L.germ 0 u := by
  let ψ : AddChar (ι → ℚ) R := ⟨(L.germ · 0), (L.eq_germ (zero_mem _) (by simp)).symm.trans L.zero, fun a b => by
    simpa using L.germ_add (u := 0) (w := 0) a b contDiffAt_const contDiffAt_const⟩
  suffices ψ a = 1 by simpa [show L.germ a 0 = 1 from this] using L.germ_add (u := 0) a 0 contDiffAt_const d
  obtain ⟨b, h⟩ := eventually_atTop.1 (L.eventually_germ (u := 0) one_le_two 1 contDiffAt_const (by simp))
  have h (n : ι → ℕ) l : ψ (n · : ι → ℚ) = 1 := sub_eq_zero.1 ((pow_one _).symm.trans (h n l))
  have nat (n : ι → ℕ) : ψ (n ·) = 1 := by rw [← mul_one (ψ _), ← h b le_rfl, ← ψ.map_add_eq_mul, h b le_rfl, ← h (n + b) le_add_self]; congr 1; ext; simp
  obtain ⟨⟨m, m0⟩, k⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) a
  choose z e using k
  lift m to ℕ using le_of_lt m0
  have pow : ψ a ^ m = 1 := by
    rw [← nat (z · |>.toNat), ← mul_one (_ ^ m), ← nat (-z · |>.toNat), ← ψ.map_nsmul_eq_pow, ← ψ.map_add_eq_mul]
    congr 1; ext i
    simp [← show (z i : ℚ) = m * a i by simpa using e i]; norm_cast; omega
  obtain ⟨f, i, k⟩ := exists_bundle x a (u := 0) contDiffAt_const
  have nil : IsNilpotent (ψ a - 1) := by rw [← show _ = ψ a from L.eq_germ i k]; exact L.isNilpotent i
  obtain ⟨c, e⟩ : ψ a - 1 ∣ ∑ i ∈ range m, (ψ a ^ i - 1) := dvd_sum fun _ _ => sub_one_dvd_pow_sub_one ..
  have unit := ((Commute.all _ c).isNilpotent_mul_right nil).isUnit_add_left_of_commute
    ((Ne.isUnit (a := (m : ℂ)) (Nat.cast_ne_zero.2 (Int.natCast_pos.1 m0).ne')).map (algebraMap ℂ R)) (.all ..)
  exact sub_eq_zero.1 (unit.mul_right_eq_zero.1 (by simp [← e, geom_sum_mul, pow]))

theorem germ_of_add {f} (c : ContDiffAt ℝ 2 u x) (d : ContDiffAt ℝ 2 w x) (e : ∀ z, f z = u z + w z) : L.germ 0 f = L.germ 0 u * L.germ 0 w := by
  rw [← L.germ_add 0 0 c d, add_zero, funext e]; rfl

theorem germ_pow {n} [NeZero n] (l : n ≤ 2) (F : Fin n → MvPolynomial σ ℂ) (d : ContDiffAt ℝ 2 u x) (h : ∀ᶠ z in 𝓝 x.1, √(∑ j, ‖(F j).eval z‖ ^ 2) = exp (u z)) :
    (L.germ 0 u - 1) ^ n = 0 := by simpa only [L.germ_eq (fun _ => Nat.cast _) d, eventually_const] using L.eventually_germ l F d h

theorem germ_flat {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {g : (σ → ℂ) → F} (c : ContDiffAt ℝ 2 g x) (z : g x = 0) {ψ : F → ℝ}
    (d : ContDiffAt ℝ 2 ψ 0) (o : fderiv ℝ ψ =o[𝓝 0] id) (c' : ContDiffAt ℝ 2 u x) (e : ∀ z, f z = u z + ψ (g z)) : L.germ 0 f = L.germ 0 u := by
  obtain ⟨Z, s, h⟩ := exists_germ x c
  have (n : ℕ) := s.exists_narrow (x := x) (by simpa [z] using h.self_of_nhds) (ψ := (n : ℝ) • ψ) (d.const_smul (n : ℝ)) (by rw [fderiv_const_smul_field]; exact o.const_smul_left _)
  choose f m k using this
  have c := ContDiffAt.comp (g := ψ) _ (z ▸ d) c
  have eq n : L.T (0, f n) = L.germ 0 (ψ ∘ g) ^ n := by
    rw [L.eq_germ ⟨_, m n⟩ (u := n • ψ ∘ g) ((h.and (k n)).mono (by simp +contextual))]
    induction n with
    | zero => simpa [L.zero] using (L.eq_germ (u := 0) (zero_mem _) (by simp)).symm
    | succ n ih => rw [pow_succ, ← ih]; exact L.germ_of_add (c.const_smul n) c (by simp [add_mul])
  rw [L.germ_of_add c' c e, ← pow_one (L.germ 0 (ψ ∘ g)), ← eq, L.eq_one_of_pow ⟨_, m 1⟩ fun n => ⟨_, m n, by simp [eq]⟩, mul_one]

theorem contDiff_eval (q : MvPolynomial σ ℂ) : ContDiff ℝ 2 (q.eval ·) := (AnalyticOnNhd.eval_mvPolynomial q).contDiff.restrict_scalars ℝ

theorem germ_re (q : MvPolynomial σ ℂ) : L.germ 0 (q.eval · |>.re) = 1 := by
  let G (w : ℂ) := w - Complex.log (1 + w + w ^ 2 / 2)
  have an : AnalyticAt ℂ G 0 := analyticAt_id.sub (.clog (by fun_prop) (by simp))
  have der : ∀ᶠ w : ℂ in 𝓝 0, HasDerivAt G (w / 2 / (1 + w + w ^ 2 / 2) * w) w := by
    filter_upwards [(show ContinuousAt (fun w : ℂ => 1 + w + w ^ 2 / 2) 0 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp))] with w m
    refine ((hasDerivAt_id' w).sub ((((hasDerivAt_id' w).const_add 1).fun_add ((hasDerivAt_pow 2 w).div_const 2)).clog m)).congr_deriv ?_
    rw [one_sub_div (Complex.slitPlane_ne_zero m)]; push_cast; ring
  let p := q - .C (q.eval x.1)
  have c := contDiff_eval (.C (q.eval x.1).exp * (1 + p + p ^ 2 * .C 2⁻¹))
  have ne : MvPolynomial.eval x.1 (.C (q.eval x.1).exp * (1 + p + p ^ 2 * .C 2⁻¹)) ≠ 0 := by simp [p]
  have z : p.eval x.1 = 0 := by simp [p]
  have d : ContDiffAt ℝ 2 (G · |>.re) 0 := Complex.reCLM.contDiff.comp_contDiffAt _ (an.contDiffAt.restrict_scalars ℝ)
  have d' : ContDiffAt ℝ 2 (fun z => (q.eval z).re - (G (p.eval z)).re) x :=
    (Complex.reCLM.contDiff.comp (contDiff_eval q)).contDiffAt.sub (.comp (g := (G · |>.re)) _ (z.symm ▸ d) (contDiff_eval p).contDiffAt)
  rw [L.germ_flat (contDiff_eval p).contDiffAt z d (.of_bound fun ε e => ?_) d' (by simp), ← sub_eq_zero, ← pow_one (_ - 1)]
  · refine L.germ_pow one_le_two (fun _ => .C (q.eval x.1).exp * (1 + p + p ^ 2 * .C 2⁻¹)) d' ((c.continuous.continuousAt.eventually_ne ne).mono fun z n => ?_)
    have n : 1 + p.eval z + p.eval z ^ 2 * 2⁻¹ ≠ 0 := by simpa using n
    rw [show (q.eval z).re - (G (p.eval z)).re = (q.eval x.1).re + log ‖1 + p.eval z + p.eval z ^ 2 * 2⁻¹‖ by simp [G, p, Complex.log_re]; ring_nf,
      exp_add, exp_log (norm_pos_iff.2 n), Fin.sum_univ_one, sqrt_sq (norm_nonneg _)]
    simp [Complex.norm_exp]
  filter_upwards [der, (show ContinuousAt (fun w : ℂ => ‖w / 2 / (1 + w + w ^ 2 / 2)‖) 0 by fun_prop (disch := simp)).eventually_le_const (u := ε) (by simpa)] with w h l
  rw [show fderiv ℝ (G · |>.re) w = _ from (Complex.reCLM.hasFDerivAt.comp w h.complexToReal_fderiv).fderiv]
  grw [ContinuousLinearMap.opNorm_comp_le, norm_smul, norm_mul, l]; simp

theorem germ_sq (q : MvPolynomial σ ℂ) (z : q.eval x.1 = 0) : (L.germ 0 (‖q.eval ·‖ ^ 2 / 2) - 1) ^ 2 = 0 := by
  have c : ContDiff ℝ 2 fun w : ℂ => log (1 + ‖w‖ ^ 2) := (contDiff_const.add (contDiff_norm_sq ℂ)).log fun _ => by positivity
  have d := ((c.comp (contDiff_eval q)).div_const 2).contDiffAt (x := x.1)
  rw [L.germ_flat (contDiff_eval q).contDiffAt z (((contDiff_norm_sq ℂ).sub c).div_const 2).contDiffAt (.of_bound fun ε e => ?_) d (by simp [sub_div])]
  · exact L.germ_pow le_rfl ![1, q] d (.of_forall fun z => by rw [exp_half, Function.comp, exp_log (by positivity)]; simp)
  filter_upwards [(show ContinuousAt (fun w : ℂ => |1 - 1 / (1 + ‖w‖ ^ 2)|) 0 by fun_prop (disch := simp)).eventually_le_const (u := ε) (by simpa)] with w l
  have := ((hasDerivAt_id' _).fun_sub (((hasDerivAt_id' (‖w‖ ^ 2)).const_add 1).log (by positivity))).div_const 2
  have := (this.comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt).fderiv
  rw [Function.comp_def] at this; rw [this]
  grw [← l, norm_smul, norm_nsmul_le]; simp; linarith

theorem germ_smul (q : MvPolynomial σ ℂ) (z : q.eval x.1 = 0) : ∃ y, ∀ t : ℝ, L.germ 0 (t * ‖q.eval ·‖ ^ 2) = 1 + (t : ℂ) • y := by
  have d := ((contDiff_eval q).norm_sq ℂ).contDiffAt (x := x.1)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AddChar ℝ R, ∀ t, ψ t = L.germ 0 (t * ‖q.eval ·‖ ^ 2) := ⟨⟨fun t => L.germ 0 (t * ‖q.eval ·‖ ^ 2),
    (L.eq_germ (zero_mem _) (by simp)).symm.trans L.zero, fun _ _ => L.germ_of_add (contDiffAt_const.mul d) (contDiffAt_const.mul d) fun _ => add_mul ..⟩, fun _ => rfl⟩
  have pos t (l : 0 ≤ t) : (ψ t - 1) ^ 2 = 0 := by
    rw [hψ, ← L.germ_sq (.C (√(2 * t) : ℂ) * q) (by simp [z])]; congr! 4; simp [mul_pow, l]; ring
  have sq t : (ψ t - 1) ^ 2 = 0 := (le_total 0 t).elim (pos t) fun l => by
    have e : ψ t * ψ (-t) = 1 := by simp [← ψ.map_add_eq_mul]
    linear_combination ψ t ^ 2 * pos (-t) (by simpa) - (ψ t * ψ (-t) + 1 - 2 * ψ t) * e
  let y : ℝ →+ R := .mk' (ψ · - 1) fun s t => smul_right_injective R (two_ne_zero' ℂ) <| by
    have := sq (s + t)
    simp only [two_smul, ψ.map_add_eq_mul] at this ⊢
    linear_combination this - ψ t ^ 2 * sq s - (2 * ψ s - 1) * sq t
  have hy t : y t = ψ t - 1 := rfl
  obtain ⟨f, s, h⟩ := exists_germ x d
  obtain ⟨r, m⟩ := s.exists_ball
  refine ⟨y 1, fun t => ?_⟩
  rw [← hψ, ← sub_eq_iff_eq_add', ← hy, ← sub_eq_zero]
  refine L.eq_zero (t := r) (b := 1) (b' := -y 1) (b'' := -1) fun n => ?_
  have l : |Int.fract (n • t)| ≤ 1 := Int.abs_fract.trans_le (Int.fract_lt_one _).le
  refine ⟨_, m _ l, (Int.fract (n • t) : ℝ), by rwa [Complex.norm_real], ?_⟩
  rw [L.eq_germ ⟨_, m _ l⟩ (u := (Int.fract (n • t) * ‖q.eval ·‖ ^ 2)) (h.mono (by simp +contextual)), ← hψ,
    eq_add_of_sub_eq (hy (Int.fract _)).symm, show y (Int.fract (n • t)) = n • y t - ⌊n • t⌋ • y 1 by rw [← map_nsmul, ← map_zsmul, zsmul_one, ← map_sub]; rfl, Int.fract]
  generalize ⌊n • t⌋ = k
  rw [mul_one, nsmul_eq_mul n t]; module

variable [DecidableEq σ]

theorem germ_hess (d : ContDiffAt ℝ 2 u x) : L.germ 0 u = L.germ 0 fun z => quadratic (hess u x) (z - x) / 4 := by
  obtain ⟨q, ψ, c, o, e⟩ := exists_taylor d
  have r : ContDiffAt ℝ 2 (q.eval · |>.re) x.1 := (Complex.reCLM.contDiff.comp (contDiff_eval q)).contDiffAt
  rw [L.germ_of_add (u := fun z => (q.eval z).re + ψ (z - x.1)) (r.add (.comp (g := ψ) (f := (· - x.1)) _ (by simpa) (by fun_prop))) (by fun_prop) e,
    L.germ_flat (g := (· - x.1)) (by fun_prop) (sub_self _) c o r fun _ => rfl, germ_re, one_mul]

theorem sum_germ {κ : Type} [Fintype κ] {c : κ → ℂ} {u : κ → (σ → ℂ) → ℝ} (d : ∀ k, ContDiffAt ℝ 2 (u k) x)
    (z : ∀ n (B : Matrix (Fin n) σ ℂ), ∑ k, c k * (B * hess (u k) x * Bᴴ).det = 0) : ∑ k, c k • L.germ 0 (u k) = 0 := by
  simp only [L.germ_hess (d _)]
  refine sum_eq_zero_of_minors ⟨fun H => L.germ 0 fun z => quadratic H (z - x.1) / 4, (L.eq_germ (zero_mem _) (by simp [quadratic])).symm.trans L.zero, fun _ _ =>
    L.germ_of_add (by fun_prop) (by fun_prop) fun _ => by simp only [quadratic, Matrix.add_apply, mul_add, add_mul, sum_add_distrib, Complex.add_re, add_div]⟩
    (fun ξ => ?_) (fun k => isHermitian_hess (d k)) z
  refine (L.germ_smul (.C 2⁻¹ * ∑ j, (.X j - .C (x.1 j)) * .C (ξ j)) (by simp)).imp fun y h t => ?_
  rw [← h t, AddChar.coe_mk]
  refine congrArg (L.germ 0) (funext fun z => ?_)
  rw [quadratic, show ∑ j, ∑ l, _ = t * ((∑ j, (z j - x.1 j) * ξ j) * (starRingEnd ℂ) (∑ j, (z j - x.1 j) * ξ j)) by
    rw [map_sum, sum_mul_sum]; simp only [mul_sum]; congr! 2; simp [vecMulVec_apply]; ring, Complex.mul_conj']
  simp [← Complex.ofReal_pow]; ring

end Local
end Arakelov.Locus
