import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.SubspaceSpreading
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.FlagFromSteps
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.Defs

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Graphs MeasureTheory Set Filter Topology Lin.Sub
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
open Plane.Band
namespace Cost.Target
open Box
variable {P : Plane L Z} (T : Target P) (S : Source) {F : Z → L.SubspaceFlag}

def boxOf (f : Stepwise F) (c : ∀ z, (F z).In P.ConstW) (b : ℕ) : T.B.BandFlag := stairs b (fun t => T.spread S (f.comp (· t)) (c · t)) (2 * b ^ 2)

theorem lawSupportedIn_spread {N : Z → L.Sub Unit} (n : Stepwise N) (c) : (T.spread S n c).LawSupportedIn (Icc (-1) 0) := by
  have p : 0 < (S.h / 4)⁻¹ := by have := S.pos; positivity
  refine lawSupportedIn_Icc_iff.2 ⟨?_, fun t l => ?_⟩ <;> rw [spread, GaussianFoundations.Flag.smul_apply _ p, map_apply]
  · rw [Marking.V_of_le _ _ (by rw [div_inv_eq_mul, ← T.mass_source, neg_one_mul]), Flag.Map.top]
  · rw [Marking.V_of_pos _ _ (div_pos l p), Flag.Map.bot]

theorem d2_spread_le {N : Z → L.Sub Unit} (n : Stepwise N) (c) (A : T.B.J) :
    d2 (T.spread S n c) ((ind A).shift (-1)) ^ 2 ≤ dist (T.spread S n c) ((ind A).shift (-1)) :=
  (d2_sq_le_dist (T.lawSupportedIn_spread S n c) (lawSupportedIn_Icc_iff.2 ⟨by simp [ind_apply], fun t l => by
    rw [shift_apply, ind_apply, ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩)).trans (by simp)

variable [Linear Z]

theorem eventually_boxOf : ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ {S : Source} {R F}, S.Suits x R → ∀ (f : Fine R x F) c (b : ℕ),
    (∀ z, (T.source S).ψ z ≠ 0 → Diffuse (F z)) → 0 < b → (b : ℝ) ^ 2 ≤ x →
      T.FunctionalBoundedBy (C * b * √S.h) (T.boxOf S f.1 c b) ∧ T.Imitates x R F (T.boxOf S f.1 c b) ∧ Size (3 * b) (T.boxOf S f.1 c b) := by
  obtain ⟨C, C0, cheap⟩ := T.eventually_spread_functional_le_sqrt
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [cheap, T.eventually_flagDefectAtScaleLeak_spread_le, T.eventually_scale, eventually_ge_atTop ((2 * C + 4) ^ 2), eventually_mul_le 2 (m := 49) (n := 500),
    eventually_mul_le 1 (m := 41) (n := 300), eventually_mul_le 1 (m := 2) (n := 40)] with x cheap leak sc big two one one' S R F s f c b dif p bx
  have x1 : 1 ≤ x := by linarith [sc.two_le]
  have b1 : (1 : ℝ) ≤ b := mod_cast p
  have i0 : 0 ≤ (b : ℝ)⁻¹ := by positivity
  have bx' : (2 * C + 4) * b ≤ x := by nlinarith [sq_nonneg (2 * C + 4 - b)]
  have b4 : 4 * b ≤ x := by nlinarith
  let A t := T.spread S (f.1.comp (· t)) (c · t)
  have e (k : ℕ) : ((k + 1 : ℕ) / b : ℝ) = k / b + (b : ℝ)⁻¹ := by simp [add_div]
  have top : ((2 * b ^ 2 : ℕ) / b : ℝ) = 2 * b := by push_cast; field_simp
  have cA t := (cheap s (f.comp (· t)) (c · t)).smul i0
  have sA t : Size (b : ℝ)⁻¹ ((b : ℝ)⁻¹ • A t) := by
    simpa using (Size.size_of_lawSupportedIn (y := A t) T.B.rk_top zero_le_one (Eventually.mono (T.lawSupportedIn_spread ..) fun _ m => ⟨m.1, m.2.trans zero_le_one⟩)).smul i0
  have both (k : ℕ) : T.FunctionalBoundedBy (k / b * (C * √S.h)) (stairs b A k) ∧ Size (b + k / b) (stairs b A k) := by
    induction k with
    | zero =>
      refine ⟨by simpa [stairs, -const_zero] using FunctionalBoundedBy.shift (T := T) (Y := GaussianFoundations.Flag.const 0) .zero b, .size_of_lawSupportedIn T.B.rk_top (by positivity) (lawSupportedIn_Icc_iff.2 ?_)⟩
      exact ⟨by simp [stairs, const_apply], fun t l => by simp at l; simp [stairs, const_apply, l.not_ge]⟩
    | succ k ih => rw [e, add_mul, ← add_assoc]; exact ⟨ih.1.add (cA _), ih.2.add (sA _)⟩
  have near {τ : Aut L} {y η} (n : (T.source S).ψ y ≠ 0) (z : 0 ≤ η) (h : d2 (τ • F y) (F y) ≤ η ^ 2) t : exc (τ • F y t) (F y t) ≤ 2 * η :=
    ((dif y n).excess_le_of_diffuse_of_dist_le (z := τ • F y) z (by rw [dist_comm]; exact (GaussianFoundations.Flag.dist_le_d2 ..).trans (by simpa using h)) t).2
  refine ⟨(both _).1.mono (by rw [top]; linarith), ⟨fun {g} fine h => ?_, fun {g η} z h => ?_⟩, (both _).2.mono (by linarith)⟩
  · suffices ∀ k : ℕ, (k / b : ℝ) ≤ 2 * b → T.flagDefectAtScaleLeak x g (stairs b A k) ≤ k / b * (2 * x⁻¹ ^ 40) from (this _ top.le).trans (by
      rw [top]; calc _ = 4 * b * (1 * x⁻¹ ^ 40) := by ring
        _ ≤ x * x⁻¹ ^ 2 := by gcongr
        _ = _ := by field_simp)
    intro k; induction k with
    | zero =>
      refine fun _ => ((T.crossing x).integrates_spill g _).le (Integrates.zero.congr (fun _ => rfl) (by simp)) fun t => ?_
      rw [stairs, const_apply]; split_ifs <;> simp
    | succ k ih =>
      rw [e]; intro l
      have k0 : 0 ≤ (k / b : ℝ) := by positivity
      have small {a : ℝ} (l : a ≤ 2 * b) : a * (C * √S.h) ≤ x := by grw [l, Real.sqrt_le_one.2 S.le_one]; linarith
      refine (sc.flagDefectLeakAddLe ((both k).1.mono (small (by linarith))) ((cA _).mono (small (by linarith))) ((both k).2.norm_le.trans (by linarith))
        ((sA _).norm_le.trans (by linarith))).trans ?_
      have a := ((T.crossing x).crossingFlagDefectLeak_const_smul g _ i0).trans_le (mul_le_mul_of_nonneg_left (leak s (f.comp (· (b - k / b))) (c · _) fine fun p m z n y o e =>
        (near (η := x⁻¹ ^ 500) o (by positivity) (pow_mul x⁻¹ 500 2 ▸ h p m z n y (mem_of_source s o) e) _).trans two) i0)
      have o : x⁻¹ ^ 300 ≤ (b : ℝ)⁻¹ * x⁻¹ ^ 40 := ((one_mul _).ge.trans one).trans (by rw [pow_succ']; gcongr; linarith)
      exact (add_le_add (add_le_add (ih (by linarith)) a) o).trans (by linarith)
  · have : 8 * b ≤ x ^ 3 := by nlinarith [sc.two_le, pow_le_pow_right₀ x1 (by norm_num : 2 ≤ 3)]
    rcases le_total η 1 with l | l
    · suffices ∀ k : ℕ, moves g (stairs b A k) ≤ k / b * (2 * (2 * η)) from (this _).trans (by rw [top]; nlinarith)
      intro k; induction k with
      | zero => exact (dist_le_zero.2 (GaussianFoundations.Flag.map_const (T.B.toMap g) b)).trans (by simp)
      | succ k ih =>
        rw [e, add_mul]
        exact (moves_add ..).trans (add_le_add ih ((moves_smul _ _ i0).trans_le (mul_le_mul_of_nonneg_left (T.moves_spread S _ _ fun u n y o =>
          near o z ((h u n y (mem_of_source s o)).trans (pow_le_pow_of_le_one z l (by norm_num))) _) i0)))
    · have n : ‖T.boxOf S f.1 c b‖ ≤ _ := (both _).2.norm_le
      have := (moves_le_d2 g (T.boxOf S f.1 c b)).trans (d2_triangle _ 0 _)
      rw [d2_zero, d2_comm, d2_zero, norm_gate_smul] at this
      nlinarith

theorem eventually_dist_cells : ∀ᶠ x : ℝ in atTop, ∀ {S : Source} {R η N}, S.Suits x R → T.reach * Real.log x ≤ R → ∀ (f : Fine R x N) c, 0 ≤ η →
    (∀ y ∈ T.zone R, ∀ z ∈ T.zone R, (∃ π : GaussianInt, T.χ z = T.χ y * π) → dist (N y) (N z) ≤ η) →
      dist (T.spread S f.1 c) ((ind (jet T.B.K (cellwise (P.K T.B.w) T.B.ψ N))).shift (-1)) ≤ 5 * η + 2 * x⁻¹ := by
  obtain ⟨C, C0, low⟩ := T.ht_cells
  filter_upwards [T.eventually_dist, T.eventually_far, T.eventually_isTestProfileCrossing, T.eventually_energy, eventually_ge_atTop 1, eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_mul_le 16 (m := 7) (n := 49), eventually_mul_le 2 (m := 8) (n := 48),
    eventually_mul_le 4 (m := 8) (n := 50)] with x d far k en x1 xC lx seven two four S R η N s r f c η0 near
  obtain ⟨X, h⟩ := far s
  replace h := h f c
  replace d := @d S R N s _ _ X h
  generalize T.crossing x = X' at *
  have R1 : 1 ≤ R := by linarith [s.near, S.low]
  have ξ0 : 0 ≤ T.far x := Real.one_le_exp_iff.1 ((one_le_pow₀ x1).trans (T.pow_le_exp_far x1))
  have ξR : T.far x + 1 ≤ R := by rw [Target.far]; linarith
  have w z := (c z).2
  have eβ : X'.β = X.β := k.β_eq.trans h.β_eq.symm
  have side {B : P.Band} {X : B.Crossing} (k : T.Probes X (x⁻¹ ^ 50) (T.far x) (x⁻¹ ^ 49)) (z : ∀ z, B.ψ z ≠ 0 → z ∈ T.zone R) :=
    X.mean_add.ge.trans (X.mean_le η0 fun p m => X.beyond_cellwise_le m f.1 w (by
      filter_upwards [k.frobenius p m, X.ae_ne_zero m] with v ⟨_, π, e⟩ ne y n
      have o := (stripOn_ne_zero.1 (k.β_eq ▸ n)).1
      exact near _ (z _ (ne y n)) y ⟨o.1, abs_le.2 ⟨by linarith [o.2.1], by linarith [o.2.2, h.le_half]⟩⟩
        ⟨π, by rw [← e, ← T.mul _ (z _ (ne y n)).1, inv_mul_cancel_right]⟩))
  have a := side h.1 fun _ => mem_of_source s
  have a' := side k fun z n => (targetProfileOn_ne_zero.1 n).imp_right fun o => abs_le.2 ⟨by linarith [o.1], by linarith [o.2]⟩
  have b := h.sh_le f.1 w (le_cellwise _ _ N)
  have b' := k.sh_le f.1 w (le_cellwise _ _ N)
  have E := en 1 f.finite.toFinset f (by simp; linarith) (by simpa)
  simp only [mul_one, Crossing.K, eβ] at E a' b'
  have k0 := X.corank_K_pos
  have u0 := mul_pos (Real.exp_pos (T.far x)) k0
  have y := P.ht_cellwise_le X.profile X.probe.lt f.1 c (f.isPartition _) (fun _ _ _ a _ b _ _ => (eq_of_mem_cellOf a).trans (eq_of_mem_cellOf b).symm)
    (mul_pos (by positivity) u0).le E
  replace low := low (f.mono R1 le_rfl) x1 c
  have val : (jet T.B.K (cellwise (P.K T.B.w) T.B.ψ N)).1 = cellwise (P.K T.B.w) T.B.ψ N := sup_eq_left.2 (le_cellwise ..)
  refine (d y.1 (le_cellwise ..) (y.2.trans ?_) (val.symm ▸ low.1) ((congrArg ht val).trans_le (low.2.trans ?_))).trans ?_
  · have ν := h.comass_le' h.pos (by linarith [h.le_half])
    have lo : T.B.w * (Real.exp (T.far x) * cork X.K) ≤ comass X.β := by
      rw [mul_left_comm, h.width_mul_corank_eq_sq_div_two h.pos, sq, h.β_eq]; exact (T.comass_stripOn h.pos.le h.pos.le).1
    have i := X.profile.profile.integrable_mul Z.continuous_exp
    have j := ((f.1.comp rk).integrable X.profile.profile.integrable).const_mul (Real.exp (T.far x))
    have := integral_mono ((f.1.comp (1 - rk ·)).integrable i) (i.sub' j) fun z => by
      by_cases n : X.β z = 0; · simp [n]
      have : Real.exp (T.far x) ≤ Z.exp z := Real.exp_le_exp.2 (stripOn_ne_zero.1 (h.β_eq ▸ n)).1.2.1.le
      dsimp only; linarith [mul_le_mul_of_nonneg_right this (mul_nonneg (X.profile.nonneg z) (rk_nonneg (N z)))]
    have e : ∫ z, X.β z * rk (N z) = T.B.w * cork X.K * sh X.K (cellwise (P.K T.B.w) X.β N) := by
      rw [mul_assoc, corank_mul_share]; exact (X.probe.fibred.excess_cellwise_kernel f.1 fun z => X.probe.fibred.hasShare (w z)).symm
    rw [integral_sub i j, integral_const_mul, e, ← comass] at this
    have w1 : (1 : ℝ) ≤ T.B.w := by linarith [T.four_le]
    have v0 := (mul_pos X.w_pos u0).le
    refine (add_le_add this ((div_le_self (mul_pos (by positivity) u0).le w1).trans (le_mul_of_one_le_left (mul_pos (by positivity) u0).le w1))).trans ?_
    change _ ≤ comass X.β * (1 - sh X.K (cellwise (P.K T.B.w) X.β N) + _)
    linarith [mul_le_mul_of_nonneg_right ν (sh_nonneg X.K (cellwise (P.K T.B.w) X.β N)), mul_le_mul_of_nonneg_left two v0, mul_le_mul_of_nonneg_left four v0,
      mul_le_mul_of_nonneg_right lo (by positivity : 0 ≤ x⁻¹ ^ 8), mul_le_mul_of_nonneg_left (sh_le_one X.K (cellwise (P.K T.B.w) X.β N)) (mul_nonneg v0 h.pos.le)]
  · grw [xC, ← sq]; exact pow_le_pow_right₀ x1 (by norm_num)
  have small {μ : ℝ} (l : S.h / 4 ≤ μ) : 2 * x⁻¹ ^ 49 / μ ≤ x⁻¹ / 2 := by
    grw [div_le_iff₀ (by linarith [S.pos]), ← l, ← s.thick]; linarith
  rw [val, rk_jet, T.B.fibred.sh_cellwise f.1 w]; simp only [Marking.poly, Crossing.probe_w, Crossing.K] at b ⊢
  linarith [small (T.mass_source S).ge, small (μ := mass T.B.ψ) (by linarith [T.quarter_le, S.le_one]),
    X.mean_nonneg fun _ m => X.beyond_nonneg (cellwise (P.K T.B.w) X.β N) (cellwise (P.K T.B.w) (T.source S).ψ N) m,
    X'.mean_nonneg fun _ m => X'.beyond_nonneg (cellwise (P.K T.B.w) X.β N) (cellwise (P.K T.B.w) T.B.ψ N) m]

end Cost.Target
end FiniteCoverTheory
