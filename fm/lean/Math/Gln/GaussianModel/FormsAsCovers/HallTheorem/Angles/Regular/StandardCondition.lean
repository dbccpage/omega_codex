import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.Main
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.HilbertComplexes
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.CentralChargePositivityMoment
import Gln.GaussianModel.AllRanks.Complexes.StabilityConditions

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {s : Scale r} {σ : Stability (𝔸.Mod R)} {θ : ℝ} {X : 𝔸.Mod R}

def stray (N : ℕ) (X : 𝔸.Mod R) : ℝ := ∑ n ∈ .Icc (-N : ℤ) N, (∑' j, if j = 0 then 0 else X.obj.hl (n • 𝔸.h) j).toReal

def rowBound (r : ℕ) (n : ℤ) : ℕ := ((space r).exists_tsum_cohomologyLength_le n).choose

theorem tsum_le (X : 𝔸.Mod R) (n : ℤ) : ∑' j, X.obj.hl (n • 𝔸.h) j ≤ .ofReal (rowBound r n * ‖X‖) := by
  rw [ENNReal.ofReal_mul (by simp), FinPart.ofReal_norm]
  simpa using show _ ≤ (rowBound r n : ENNReal) * _ from ((space r).exists_tsum_cohomologyLength_le n).choose_spec R ((𝔸.toSpace.push R).obj X.obj)

theorem chi_le (X : 𝔸.Mod R) (n : ℕ) : |X.obj.chi (n • 𝔸.h)| ≤ rowBound r n * ‖X‖ := by
  obtain ⟨N, z⟩ := exists_degrees X.2 (n • 𝔸.h)
  rw [chi, finsum_eq_sum_of_support_subset (s := .Icc (-N : ℤ) N) _ fun j m => Finset.mem_Icc.2 (abs_le.1 (not_lt.1 fun l => m (by simp [z j l])))]
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_ (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by simp) (by simp))
    ((ENNReal.sum_le_tsum (.Icc (-N : ℤ) N)).trans (tsum_le X n))))
  simp [ENNReal.toReal_sum fun _ _ => cohomologyLength_ne_top₂ X.2 _ _]

theorem tendsto_arg (w : ℂ) : Tendsto (fun n : ℕ => r * (w + n).arg) atTop (𝓝 0) := by
  have := ((Complex.continuousAt_arg (x := 0 + 1) (by simp)).tendsto.comp ((tendsto_const_div_atTop_nhds_zero_nat w).add_const 1)).const_mul (r : ℝ)
  rw [zero_add, Complex.arg_one, mul_zero] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun n p => congrArg _ ((Complex.arg_mul_real (r := n) (by positivity) _).symm.trans ?_))
  simp [add_mul, p.ne']

theorem cuts_twist (s : Setting r) (σ : Stability s.D) (a θ Y) :
    σ.Cuts θ ((s.T a).obj ((σ.comap (s.T a)).lo θ Y)) ((s.T a).obj Y) ((s.T a).obj ((σ.comap (s.T a)).hi θ Y)) :=
  have c := (σ.comap (s.T a)).cuts θ Y
  ⟨c.1.map _, c.2, c.3⟩

variable [NeZero r]

theorem below_fraction (st : Standard s σ) (v : 1 ≤ s.v) (d : Divisible 𝔸) {a : ℚ} (m : a ∈ Set.Icc 0 1) (l : σ.below θ X) :
    σ.below θ ((FinPart.map (𝔸.twist R (d.deg a))).obj X) := by
  obtain ⟨q, k, big, rfl⟩ : ∃ q k : ℕ, r < q ∧ a = k / q := ⟨a.den * (r + 1), a.num.toNat * (r + 1), Nat.le_mul_of_pos_left _ a.pos, by
    push_cast; rw [mul_div_mul_right _ _ (by positivity), ← Int.cast_natCast a.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.2 m.1), Rat.num_div_den]⟩
  have q0 : (0 : ℚ) < q := mod_cast big.pos
  have e {a b} (c) (e : a + b = c) : (FinPart.map (𝔸.twist R (d.deg b))).obj ((FinPart.map (𝔸.twist R (d.deg a))).obj X) ≅
    (FinPart.map (𝔸.twist R (d.deg c))).obj X := ObjectProperty.isoMk _ ((𝔸.twistAdd R _ _ _ (by rw [← e, map_add])).app X.obj)
  suffices ∀ k ≤ q, σ.below θ ((FinPart.map (𝔸.twist R (d.deg (k / q)))).obj X) from this k (mod_cast (div_le_one q0).1 m.2)
  obtain ⟨n, h⟩ : ∃ n : ℕ, ∀ k ≤ q, σ.below (θ + n) ((FinPart.map (𝔸.twist R (d.deg (k / q)))).obj X) := by
    obtain ⟨_, b, h⟩ := σ.bounded_of_finite fun k : Fin (q + 1) => (FinPart.map (𝔸.twist R (d.deg (k / q)))).obj X
    exact (exists_nat_ge (b - θ)).imp fun n _ k _ => (h ⟨k, by omega⟩).2.mono
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine ih fun k => ?_
    induction k with
    | zero => exact fun _ => (l.mono (by simp)).of_iso (ObjectProperty.isoMk _ ((eqToIso (by simp) ≪≫ 𝔸.twistZero R : 𝔸.twist R (d.deg ((0 : ℕ) / q)) ≅ _).app X.obj).symm)
    | succ k ih =>
      refine fun le => below.of_iso (σ.below_iff.2 fun Q u f => ObjectProperty.hom_ext _ ?_) (e (a := k / q) (b := 1 / q) _ (by push_cast; ring))
      obtain ⟨x, mem, no⟩ := d.sections (1 / q) (by positivity)
      refine eq_zero_of_sections d.deg mem no f.hom (fun _ => FinPart.perp_iff.1 ((ih (by omega)).perp u) _) fun i lt j j1 => ?_
      have b : σ.below (θ + n + 2) ((FinPart.map (𝔸.twist R (d.deg (k / q + -(i * (1 / q)))))).obj X) := by
        obtain c | c := le_total i k
        · convert (h (k - i) (by omega)).mono (θ := θ + n + 2) using 5; rw [Nat.cast_sub c]; ring
        · have t := st.turns_twist (n := -1) (by simpa)
          rw [← d.one, ← map_zsmul] at t
          exact ((t.below (h (k + q - i) (by omega))).mono (by have := s.le; angles)).of_iso (e _ (by rw [Nat.cast_sub (by omega)]; simp; field_simp; ring))
      have : (1 : ℝ) ≤ j := mod_cast j1
      exact (FinPart.perp_iff.1 (((b.of_iso (e _ rfl).symm).shift (θ := θ + n) j (by nlinarith [two_le_pi])).perp u)).of_iso (FinPart.shiftIso ..) (.refl _)

theorem turns_fraction (st : Standard s σ) (v : 1 ≤ s.v) (d : Divisible 𝔸) {a : ℚ} (m : |a| ≤ 1) :
    σ.Turns σ.toSlicing (FinPart.map (𝔸.twist R (d.deg a))).obj s.ε := by
  have h {a} (m : |a| ≤ 1) : σ.Raises σ.toSlicing (FinPart.map (𝔸.twist R (d.deg a))).obj s.ε := fun θ X l => by
    obtain ⟨_, _⟩ := abs_le.1 m
    obtain p | p := le_total 0 a; exact (below_fraction st v d ⟨p, ‹_›⟩ l).mono (by linarith [s.pos])
    exact ((st.turns_twist (n := -1) (by simpa)).below (below_fraction st v d (a := a + 1) ⟨by linarith, by linarith⟩ l)).of_iso
      (ObjectProperty.isoMk _ ((𝔸.twistAdd R (d.deg (a + 1)) (-1 • 𝔸.h) (d.deg a) (by simp [d.one])).app X.obj))
  exact ⟨h m, fun θ X u => σ.above_iff.2 fun Y l => FinPart.perp_iff.2 <| (Perp.map_iff (𝔸.twist R (d.deg (-a)))).1 <|
    (FinPart.perp_iff.1 ((h (a := -a) (by simpa) l).perp u)).of_iso (.refl _) ((𝔸.twistAdd R (d.deg a) (d.deg (-a)) 0 (by simp) ≪≫ 𝔸.twistZero R).app X.obj).symm⟩

theorem stray_le (st : Standard s σ) {N m : ℕ} (far : ∀ n ∈ Finset.Icc (-N : ℤ) N, r * (s.point - n + m : ℂ).arg < 1 / 2 ∧
    r * (starRingEnd ℂ (1 + n - s.point) + m).arg < 1 / 2) {A Q A' Q' : 𝔸.Mod R} (c : σ.Cuts (-2) A ((FinPart.map (𝔸.twist R (m • 𝔸.h))).obj X) Q)
    (c' : σ.Cuts 2 A' ((FinPart.map (𝔸.twist R (-(m • 𝔸.h)))).obj X) Q') :
    stray N X ≤ ∑ n ∈ .Icc (-N : ℤ) N, (rowBound r (n - m) * ‖A‖ + rowBound r (n + m) * ‖Q'‖) := Finset.sum_le_sum fun n mem => by
  obtain ⟨f, f'⟩ := far n mem
  have := pi_gt_three; have := s.le
  rw [show starRingEnd ℂ (1 + n - s.point) + m = starRingEnd ℂ (1 + (n + m : ℤ) - s.point) by simp; ring, Complex.arg_conj,
    ite_eq_right (by simp [Complex.arg_eq_pi_iff, s.point.im_ne_zero])] at f'
  have ge := RamanujanBound.Lines.boxCohomologyVanishesBelow_of_above (c := n - m) (j := 0) (st.turns_U.above c.3) (by push_cast; rw [← sub_add]; linarith)
  have le := RamanujanBound.Lines.boxCohomologyVanishesAbove_of_below (c := n + m) (j := 0) (st.turns_U.below c'.2) (by rw [Int.cast_zero]; linarith)
  have down {Y : 𝔸.Mod R} {c j} (z : ((𝔸.U R).obj Y.obj).hl (fun _ => c) j = 0) : Y.obj.hl (c • 𝔸.h) j = 0 := by
    simpa using (cohomologyLength_le_up ((𝔸.toSpace.push R).obj Y.obj) c j).trans z.le
  have p := mul_nonneg (rowBound r (n - m)).cast_nonneg (FinPart.norm_nonneg A); have p' := mul_nonneg (rowBound r (n + m)).cast_nonneg (FinPart.norm_nonneg Q')
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg p p') ?_
  rw [ENNReal.ofReal_add p p']; grw [← tsum_le, ← tsum_le, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have x := cohomologyLength_le_add (FinPart.isExt_iff.1 c.1) ((n - m) • 𝔸.h) j; have y := cohomologyLength_le_add (FinPart.isExt_iff.1 c'.1) ((n + m) • 𝔸.h) j
  obtain l | rfl | l := lt_trichotomy j 0
  · rw [down (Y := Q) (ge _ (by simp [RamanujanBound.Lines.mem_box]) j l)] at x; exact le_add_right (le_trans (by simp [l.ne, sub_smul]) (x.trans_eq (add_zero _)))
  · simp
  · rw [down (Y := A') (le _ (by simp [RamanujanBound.Lines.mem_box]) j l)] at y; exact le_add_left (le_trans (by simp [l.ne', add_smul]) (y.trans_eq (zero_add _)))

def scaled (s : Scale r) (u : ℝ) : CentralCharge r :=
  ∑ n, ((∑ n, (s.coef n).re)⁻¹ * s.coef n) • (Complex.ofRealCLM.comp (.proj 0)).comp (1 + (n * u) • quot (n * u))

theorem scaled_apply (u v) : scaled s u v = (∑ n, (s.coef n).re)⁻¹ * ∑ n, s.coef n * move (n * u) v 0 := by
  rw [Finset.mul_sum]; simp [scaled, move, mul_assoc, mul_add]

theorem sum_eq (s : Scale r) : ∑ n, s.coef n = (∑ n, (s.coef n).re : ℝ) := by rw [← Complex.re_sum, Shear.sum_coef]; simp

theorem tendsto_scaled (s : Scale r) : Tendsto (scaled s) (𝓝 0) (𝓝 (charge r 1)) := by
  have N0 := Shear.sum_re_coef_pos s
  refine Continuous.tendsto' (by unfold scaled; fun_prop) _ _ ?_
  ext1 v; simp only [scaled_apply, move, mul_zero, zero_smul, add_zero, ← Finset.sum_mul, sum_eq]; norm_cast
  simp [N0.ne', centralCharge_apply, Fin.sum_univ_succ (n := r) (f := fun k => (1 : Polynomial ℂ).coeff k * v k), Polynomial.coeff_one]

theorem admissible_scaled (moment : 0 < ∑ n, (s.coef n).im * n.1) {L : ℚ} (L0 : 0 < L) : Admissible (scaled s (L : ℝ)⁻¹) := fun v a b => by
  have N0 := Shear.sum_re_coef_pos s
  have ne : der v 0 ≠ 0 := fun z => a (funext (Fin.cases z fun k => by have := congrFun b k.castSucc; rw [der_apply] at this; simp at this; exact this))
  have real : ∑ n, (s.coef n).im = 0 := by rw [← Complex.im_sum, sum_eq]; rfl
  simp only [scaled_apply, move, quot_eq _ b, quot_eq (v := der v) _ (by simp [b]), b, smul_zero, add_zero, ← Finset.sum_mul, sum_eq, ← Complex.ofReal_mul,
    Complex.conj_ofReal, Complex.im_mul_ofReal, Complex.im_ofReal_mul, Complex.im_sum, inv_mul_cancel_left₀ N0.ne']
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, real, zero_mul, zero_add]
  rw [mul_assoc]; exact mul_pos (by positivity) (mul_self_pos.2 ne)

theorem good_standard (s : Scale r) (v : 1 ≤ s.v) {L : ℚ} (L0 : 0 < L) : ∃ K > 0, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B]
    [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} (d : Divisible 𝔸) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {σ : Stability (𝔸.Mod R)},
    Standard s σ → Regular.Good (s := d.setting R L0) (σ.scale _ (inv_pos.2 (Shear.sum_re_coef_pos s))) (scaled s (L : ℝ)⁻¹) K := by
  have N0 := Shear.sum_re_coef_pos s; have C1 := s.one_le_C
  obtain ⟨b, basis⟩ := Divisible.exists_basis r L0
  obtain ⟨K, K0, K1, K2⟩ : ∃ K > 0, ‖scaled s (L : ℝ)⁻¹‖ ≤ K ∧ (∑ n, rowBound r n.1 * s.C * ‖b n‖) * ∑ n, (s.coef n).re ≤ K :=
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))).exists
  refine ⟨K, K0, fun {_ _ _} _ _ _ _ _ {_} _ {𝔸} d R _ _ _ σ st => ?_⟩
  have complete : σ.Complete σ.mass := by
    have : Algebra (ZMod 0) R := Ring.toIntAlgebra R
    obtain ⟨_, ⟨adj⟩, -⟩ := Grand.GradedComplexes.exists_free R 𝔸
    have := adj.isRightAdjoint
    have : PreservesLimitsOfShape (Discrete ℕ) (𝔸.U R) := comp_preservesLimitsOfShape ..
    exact (KeepsSize.milnor ⟨by linarith, esize_U_le s, esize_le_U s⟩ (RamanujanBound.Lines.stab_milnor _) st.turns_U).complete.of_le σ.isNorm st.norm_le st.mass_le
  refine ⟨fun X => ?_, complete.of_le (c := ∑ n, (s.coef n).re) (Stability.isNorm _) (by simp [N0.ne'])
    fun _ => (σ.mass_scale _).le, K1, fun X => ?_, s.ε, by linarith [s.le, two_le_pi], (L : ℝ)⁻¹, by positivity, fun a l => turns_fraction st v d ?_⟩
  · rw [scaled_apply]; exact congrArg (_ * ·) ((st.Z_eq X).trans (Finset.sum_congr rfl fun n _ => congrArg (fun x : ℝ => s.coef n * x) (d.move_χ L0 X n).symm))
  · have := σ.mass_nonneg X
    rw [basis, σ.mass_scale]; grw [← K2, norm_sum_le, mul_assoc, mul_inv_cancel_left₀ N0.ne', Finset.sum_mul]
    exact Finset.sum_le_sum fun n _ => by rw [norm_smul, Real.norm_eq_abs]; grw [chi_le, st.norm_le]; linarith
  · rw [abs_mul, abs_of_pos L0, ← le_inv_mul_iff₀ L0, mul_one]; exact_mod_cast l

theorem test_le_of_regular (s : Scale r) (v : 1 ≤ s.v) (N : ℕ) : ∃ C ≥ 0, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B]
    [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} (_ : Divisible 𝔸) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]
    {σ : Stability (𝔸.Mod R)},
    Standard s σ → ∀ t : 𝔸.Mod R → ℝ, TriAdditive t → ∀ A ≥ 0, ∀ W ≥ 0, (∀ Y, |t Y| ≤ A * σ.mass Y + W * stray N Y) → ∀ X, |t X| ≤ C * A * σ.mass X := by
  by_cases moment : 0 < ∑ n, (s.coef n).im * n.1; swap
  · refine ⟨0, le_rfl, fun {_ _ _} _ _ _ _ _ {_} _ {_} _ _ _ _ _ _ _ t add _ _ _ _ _ X => ?_⟩
    simp [add.zero (A := X) (FinPart.isZero_iff.2 (Large.isZero_iff.2 fun a j => let ⟨M, e, _⟩ := X.obj.exists_module j
      by_contra fun n => moment (moment_pos s ⟨M.obj a, (e a ▸ cohomologyLength_ne_top₂ X.2 a j).lt_top⟩ (e a ▸ n))))]
  have N0 := Shear.sum_re_coef_pos s; have C1 := s.one_le_C
  obtain ⟨δ, δ0, e, e0, main⟩ := exists_regular r
  obtain ⟨m, m0, near, far⟩ := ((eventually_gt_atTop 0).and ((Metric.tendsto_nhds.1 ((tendsto_scaled s).comp (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ))) δ δ0).and
    ((Finset.Icc (-N : ℤ) N).eventually_all.2 fun n _ => ((tendsto_arg (r := r) (s.point - n)).eventually_lt_const one_half_pos).and
      ((tendsto_arg (r := r) (starRingEnd ℂ (1 + n - s.point))).eventually_lt_const one_half_pos)))).exists
  obtain ⟨L, L0, eq⟩ : ∃ L > 0, L * e = m := ⟨m / e, by positivity, div_mul_cancel₀ _ e0.ne'⟩
  rw [Function.comp, show (e / m : ℝ) = (L : ℝ)⁻¹ by rw [← Rat.cast_natCast, ← eq]; push_cast; field_simp] at near
  obtain ⟨K, K0, good⟩ := good_standard s v L0
  obtain ⟨C, C0, main⟩ := main _ near (admissible_scaled moment L0) K K0
  refine ⟨C, C0, fun {_ _ _} _ _ _ _ _ {_} _ {𝔸} d R _ _ _ σ st t add A A0 W W0 bd X => ?_⟩
  refine (main (d.setting R L0) (σ.scale _ (inv_pos.2 N0)) (good d st)
    t add (A * ∑ n, (s.coef n).re) (by positivity) 2 (by linarith [pi_lt_four]) (fun _ => ?_) X).trans (by rw [σ.mass_scale]; exact le_of_eq (by field_simp))
  refine ⟨W * (∑ n ∈ .Icc (-N : ℤ) N, (rowBound r (n - m) + rowBound r (n + m)) * s.C) * ∑ n, (s.coef n).re, by positivity, fun Y _ _ => (bd Y).trans ?_⟩
  simp only [Stability.mass_comap, σ.mass_scale, ← mul_add, mul_assoc, mul_inv_cancel_left₀ N0.ne']
  have c (a θ) : σ.Cuts θ _ _ _ := cuts_twist (d.setting R L0) (σ.scale _ (inv_pos.2 N0)) a θ Y
  have deg : d.deg (L * e) = m • 𝔸.h := by rw [eq, ← d.one, ← map_nsmul, nsmul_one]
  grw [stray_le (X := Y) st far ((c e _).of_iso (.refl _) (ObjectProperty.isoMk _ (eqToIso (by simp [deg]))) (.refl _))
    ((c (-e) _).of_iso (.refl _) (ObjectProperty.isoMk _ (eqToIso (by simp [deg]))) (.refl _)), Finset.sum_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) W0)
  rw [mul_assoc, add_mul]; grw [st.norm_le, st.norm_le]; gcongr
  exacts [le_add_of_nonneg_right (by simp), le_add_of_nonneg_left (by simp)]

end FormsAsCovers.Hall.Angles.Regular
