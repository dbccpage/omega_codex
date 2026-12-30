import Gln.GaussianModel.AllRanks.Chain.Tube

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec

variable {n j : ℕ} (c : Chain n) {s t τ : ℝ} {φ : Test (Fin n) ℝ} (M : ℕ) [NeZero M]

namespace Flip

variable (n) in
theorem exists_narrow {ε : ℝ} (p : 0 < ε) : ∃ φ : Test (Fin n) ℝ, φ.level ∣ M ∧ φ 0 = 1 ∧ (∀ x, 0 ≤ φ x) ∧ ∀ x, φ x ≠ 0 → x ∈ box ε M := by
  classical
  let f : ContDiffBump (0 : Euc (Fin n)) := ⟨ε / 2, ε, half_pos p, half_lt_self p⟩
  refine ⟨Test.cell (f.hasCompactSupport.toSchwartzMap f.contDiff) 0 M, Test.level_cell_dvd _ (zero_mem _) dvd_rfl, ?_, fun x => ?_, fun x => ?_⟩ <;>
    rw [Test.cell_apply _ _ (NeZero.ne _)]
  · exact (ite_eq_left (by simp)).trans (f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le))
  · split_ifs; exacts [f.nonneg, le_rfl]
  · split_ifs with m
    exacts [fun z => ⟨le_of_not_ge fun l => z (f.zero_of_le_dist (by simpa)), by simpa using m⟩, fun z => (z rfl).elim]

theorem eventually_mass {B : AtomicBall n (.sym M)} (h : B.IsSharp) : ∀ᶠ ε in 𝓝 0, ∀ φ : Test (Fin n) ℝ, (∀ x, φ x ≠ 0 → x ∈ box ε M) → B.mass φ = φ 0 := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  obtain ⟨K, -, k⟩ := f.pos.injective_iff_antilipschitz.1 h.injective_pos
  have m : (0 : ℝ) < M := mod_cast NeZero.pos M
  filter_upwards [((continuous_const_mul (K : ℝ)).tendsto' 0 0 (mul_zero _)).eventually (eventually_lt_nhds (one_div_pos.2 m))] with ε l φ z
  rw [h.mass_eq, tsum_eq_single 0 fun x => not_imp_comm.1 fun o => ?_]
  · simp
  obtain ⟨_, a, rfl⟩ := x
  have e : a.1 = 0 := funext fun i => by
    have := (norm_le_pi_norm (f.coord a) i).trans_lt (((k.le_mul_norm f.pos.map_zero _).trans (mul_le_mul_of_nonneg_left (z _ o).1 K.2)).trans_lt l)
    rw [FramedBall.coord_apply, norm_div, Real.norm_natCast, div_lt_div_iff_of_pos_right m, Real.norm_eq_abs] at this
    exact Int.abs_lt_one_iff.1 (mod_cast this)
  exact Subtype.ext (Prod.ext (by simp [FramedBall.coord_eq_smul, e, ← Pi.zero_def]) ((Window.inCell_lift _).unique (b := 0) (Window.inCell_zero.2 (z _ o).2)))

theorem mass_of_real {N : Window} (f : FramedBall n N j) (h : ∀ u a, φ (N.point (u, a)) = φ (vec u 0)) :
    f.ball.mass φ = Nat.card f.tors * ∑' t : Fin j → ℤ, f.m (fun i => t i / N.den) fun u => φ (vec u 0) := by
  have key (F : (Fin j → ℤ) → ℝ) : ∑' a : f.Atom, F a.1 = Nat.card f.tors * ∑' t, F t := by
    by_cases s : Summable F
    · rw [Summable.tsum_prod (by simpa using summable_mul_of_summable_norm s.norm (.of_finite (f := fun _ : f.tors => ‖(1 : ℝ)‖))), ← tsum_mul_left]; simp
    · rw [tsum_eq_zero_of_not_summable s, tsum_eq_zero_of_not_summable (f := fun a : f.Atom => F a.1) fun k => s (k.comp_injective (Prod.mk_left_injective (0 : f.tors)) :), mul_zero]
  simp only [AtomicBall.mass_ball, h, ← key]; rfl

theorem eventually_meanMass {B : AtomicBall n (.sym M)} (h : B.IsSharp) (r : B.rank = n) :
    ∀ᶠ ε in 𝓝 0, ∀ φ : Test (Fin n) ℝ, φ.level ∣ M → (∀ x, φ x ≠ 0 → x ∈ box ε M) → B.mass (Test.mirror φ) = B.meanMass * φ 0 := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  obtain rfl : j = n := r
  obtain ⟨q, q'⟩ := (AtomicBall.isSharp_ball f).1 h
  obtain ⟨g, G⟩ := mulVec_injective_iff_isUnit (A := f.g).1 fun _ _ e => h.injective_pos (congrArg (WithLp.toLp 2) e)
  let b : BlurredBall j j := ⟨f.toBallForms, 1, 1, Matrix.one_mul 1⟩
  let b' : BlurredBall j j := ⟨⟨g⁻¹.1ᵀ, 0, 0, le_rfl, .zero, .zero, (BallForms.posDef_add_gram_iff .zero).2 fun t _ e =>
    mulVec_injective_of_isUnit ((isUnit_transpose _).2 g⁻¹.isUnit) (e.trans (mulVec_zero _).symm)⟩, 1, 1, Matrix.one_mul 1⟩
  have d : SmoothedBallAction.IsDual b.toBallForms b'.toBallForms := by
    simp [SmoothedBallAction.IsDual, BallForms.block, b, b', q, q', ← G, fromBlocks_transpose, fromBlocks_multiply, ← transpose_mul, -coe_units_inv]
  filter_upwards [eventually_mass M (B := (b'.frame _).ball) ⟨rfl, rfl⟩] with ε one φ l z
  have l' := (Test.level_mirror_dvd φ).trans l
  have e (u a) : Test.mirror φ ((Window.sym M).point (u, a)) = Test.mirror φ (vec u 0) := by
    simp only [mirror_eq_integral]; congr with x
    refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun o => ?_)
    simp [psi_dotProduct, Window.point, Prod.mk_zero_zero, (mem_lattice_inv (NeZero.ne _)).1 (Window.inCell_lift (N := .sym M) a).mem _ (z x o).2]
  have P := SmoothedBallAction.integral_mirror d (by simp [b, b']) φ
  rw [← b.mass_frame (N := .sym M) (Window.fits_of_level l' l'), ← b'.mass_frame (N := .sym M) (Window.fits_of_level l l), one φ z, mass_of_real _ e,
    show (b.frame _).tors = ⊥ from rfl, AddSubgroup.card_bot, Nat.cast_one, one_mul] at P
  rw [mass_of_real f e, AtomicBall.meanMass_ball, ← P, ← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 (SmoothedBallAction.integral_kernel d 0 0).1).ne']; rfl

variable {c} in
theorem exists_test (S : c.Inner s) : ∃ φ, c.mirror.mass M (c.mirror.time M (-s)) φ ≠ 0 ∧
    c.mass M (c.time M s) (Test.mirror φ) = (c.ball (.sym M) (c.time M s)).meanMass * c.mirror.mass M (c.mirror.time M (-s)) φ := by
  have T := S.mirror.1.1.time_mem M
  obtain z | ⟨b, h⟩ := S.cases; swap
  · refine (c.mirror.exists_mass_ne_zero M T).imp fun φ o => ⟨o, ?_⟩
    obtain ⟨b', k, e, d⟩ := h.exists_mirror
    rw [← c.flip_time M S.1, h.flip_eq M, ← h.flip_eq 1, mass_apply, mass_apply, h.measure_eq, k.measure_eq, ← SmoothedBallAction.integral_mirror (d _) e, h.ball_eq, AtomicBall.meanMass_ball]
    have := Real.sqrt_pos.2 h.det_pos
    simp [BlurredBall.frame, SmoothedBallAction.det_flow, this.ne']
  have sh (c : Chain n) (z : c.z = 0) (t) : (c.ball (.sym M) t).IsSharp := c.ball_of_sharp _ z t ▸ AtomicBall.isSharp_sharp _
  obtain ⟨a, l, e⟩ := S.2
  have r := (c.full_of_sharp (.sym M) z S.1).2 (top_unique (((c.full_of_sharp (.sym 1) z (S.1.mono l.le)).1 e).ge.trans (realSpan_mono (c.stab_mono l.le))))
  obtain ⟨ε, p, A, B⟩ := ((eventually_meanMass M (sh c z _) r).and (eventually_mass M (sh _ (S.mirror.2.2 z) (c.mirror.time M (-s))))).exists_gt
  obtain ⟨φ, l, o, -, z⟩ := exists_narrow n M p
  have l' := (Test.level_mirror_dvd φ).trans l
  refine ⟨φ, ?_⟩
  rw [c.mirror.mass_eq_ball (.sym M) T (Window.fits_of_level l l), c.mass_eq_ball (.sym M) (S.1.time_mem M) (Window.fits_of_level l' l'), B φ z]
  exact ⟨by simp [o], A φ l z⟩

theorem exists_countable : ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ c.fullTimes M \ E, HasDerivAt (c.flip M) (-(c.ball (.sym M) t).meanMass) t ∧
    ∀ φ, c.mass M t (Test.mirror φ) = (c.ball (.sym M) t).meanMass * c.mirror.mass M (c.flip M t) φ := by
  refine ⟨_, (c.countable_not_regular.union (c.mirror.countable_not_regular.preimage neg_injective)).image (c.time M), fun t m => ?_⟩
  obtain ⟨s, S, rfl⟩ := (c.mem_fullTimes M).1 m.1
  have R : c.Regular (𝓝[≠] s) s := by_contra fun no => m.2 ⟨s, .inl ⟨S.1, no⟩, rfl⟩
  have R' : c.mirror.Regular (𝓝[≠] (-s)) (-s) := by_contra fun no => m.2 ⟨s, .inr ⟨S.mirror.1.1, no⟩, rfl⟩
  replace R' (φ) := (R' M φ).comp (continuous_neg.continuousWithinAt.tendsto_nhdsWithin (s := {s}ᶜ) fun _ => neg_injective.ne)
  simp only [Function.comp_def, eq_sub_of_add_eq (c.mirror.upto_add_mirror _ _), neg_neg, mirror_mirror, sub_sub_sub_cancel_left] at R'
  obtain ⟨β, z, e⟩ := exists_test M S
  have key : Tendsto (fun r => (c.mirror.time M (-r) - c.mirror.time M (-s)) / (c.time M r - c.time M s)) (𝓝[≠] s) (𝓝 (-(c.ball (.sym M) (c.time M s)).meanMass)) := by
    rw [eq_div_of_mul_eq z e.symm]
    refine ((R M _).div (R' β) z).neg.congr' (((R' β).eventually_ne z).mono fun r o => ?_)
    rw [Pi.div_apply, ← neg_div, ← neg_div, neg_sub, div_div_div_cancel_left' _ _ (div_ne_zero_iff.1 o).1]
  refine ⟨c.hasDerivAt_radius (F := fun r => c.mirror.time M (-r)) M S.1 key, fun φ => ?_⟩
  rw [c.flip_time M S.1, ← neg_neg (AtomicBall.meanMass _)]
  refine tendsto_nhds_unique_of_eventuallyEq (R M _) (key.neg.mul (R' φ)) (((R' β).eventually_ne z).mono fun r o => ?_)
  dsimp only; rw [neg_mul, div_mul_div_cancel₀' (div_ne_zero_iff.1 o).2, ← neg_div, neg_sub]

theorem change {S} (m : MeasurableSet S) (l : S ⊆ c.fullTimes M) (f : ℝ → ℝ) : ∫ t in c.flip M '' S, f t = ∫ t in S, (c.ball (.sym M) t).meanMass * f (c.flip M t) ∧
    (IntegrableOn f (c.flip M '' S) ↔ IntegrableOn (fun t => (c.ball (.sym M) t).meanMass * f (c.flip M t)) S) := by
  obtain ⟨E, e, d⟩ := exists_countable c M
  have p (B : AtomicBall n (.sym M)) : |B.meanMass| = B.meanMass := by
    obtain ⟨j, f, rfl⟩ := B.exists_frame; exact abs_of_nonneg (by rw [AtomicBall.meanMass_ball]; positivity)
  simpa only [abs_neg, p] using Slope.change m e ((c.strictAntiOn_flip M).injOn.mono l) (fun t T => (d t ⟨l T.1, T.2⟩).1) f

theorem ordConnected : (c.fullTimes M).OrdConnected := ⟨fun _ ⟨_, a, l, e⟩ _ B _ m => ⟨c.isLowerSet_times M m.2 B.1, a, l.trans_le m.1, e⟩⟩

theorem image_eq : c.flip M '' c.fullTimes M = c.mirror.fullTimes M :=
  Set.ext fun _ => ⟨fun ⟨_, h, e⟩ => e ▸ c.flip_mem M h, fun h => ⟨_, c.mirror.flip_mem M h, c.mirror.flip_flip M h⟩⟩

end Flip

theorem flip_sub (h : t ∈ c.fullTimes M) (h' : τ ∈ c.fullTimes M) : c.flip M t - c.flip M τ = ∫ r in t..τ, (c.ball (.sym M) r).meanMass := by
  wlog l : t ≤ τ
  · rw [← neg_sub, this c M h' h (le_of_not_ge l), ← intervalIntegral.integral_symm]
  have sub := (Flip.ordConnected c M).out h h'
  have anti := c.strictAntiOn_flip M
  have e : c.flip M '' Icc t τ = Icc (c.flip M τ) (c.flip M t) := (anti.antitoneOn.mono sub).image_Icc_subset.antisymm fun r m => by
    obtain ⟨r, R, rfl⟩ := (Flip.image_eq c M).ge ((Flip.ordConnected _ M).out (c.flip_mem M h') (c.flip_mem M h) m)
    exact ⟨r, ⟨(anti.le_iff_ge R h).1 m.2, (anti.le_iff_ge h' R).1 m.1⟩, rfl⟩
  rw [intervalIntegral.integral_of_le l, ← integral_Icc_eq_integral_Ioc]
  simpa [e, anti.antitoneOn h h' l] using (Flip.change c M measurableSet_Icc sub 1).1

theorem integral_fullTimes (f : ℝ → ℝ) :
    ∫ t in c.mirror.fullTimes M, f t = ∫ t in c.fullTimes M, (c.ball (.sym M) t).meanMass * f (c.flip M t) :=
  Flip.image_eq c M ▸ (Flip.change c M (Flip.ordConnected c M).measurableSet subset_rfl f).1

theorem integrableOn_fullTimes_iff (f : ℝ → ℝ) :
    IntegrableOn f (c.mirror.fullTimes M) ↔ IntegrableOn (fun t => (c.ball (.sym M) t).meanMass * f (c.flip M t)) (c.fullTimes M) :=
  Flip.image_eq c M ▸ (Flip.change c M (Flip.ordConnected c M).measurableSet subset_rfl f).2

theorem mass_flip : ∀ᵐ t, t ∈ c.fullTimes M → ∀ φ, c.mass M t (Test.mirror φ) = (c.ball (.sym M) t).meanMass * c.mirror.mass M (c.flip M t) φ :=
  have ⟨_, e, d⟩ := Flip.exists_countable c M; (e.ae_notMem _).mono fun t o T => (d t ⟨T, o⟩).2

theorem atoms_flip (s : c.z = 0) : ∀ᵐ t, t ∈ c.fullTimes M → ∀ ξ, ξ ∈ c.mirror.atoms (.sym M) (c.flip M t) ↔
    ∀ x ∈ c.atoms (.sym M) t, psi ((Window.sym M).point ξ ⬝ᵥ (Window.sym M).point x) = 1 := (c.mass_flip M).mono fun t e T ξ => by
  replace e := e T
  have T' := (c.flip_mem M T).1
  have s' := ((c.mem_fullTimes M).1 T).elim fun _ S => S.1.mirror.2.2 s
  have sum {φ : Test (Fin n) ℝ} (l : φ.level ∣ M) := c.hasSum_mass (.sym M) s T.1 (Window.fits_of_level l l)
  have sum' {φ : Test (Fin n) ℝ} (l : φ.level ∣ M) := c.mirror.hasSum_mass (.sym M) s' T' (Window.fits_of_level l l)
  have mem (x : (Window.sym M).Point n) : finite ((Window.sym M).point x) ∈ lattice _ (M : ℚ)⁻¹ := (Window.inCell_lift x.2).mem
  refine ⟨fun ⟨y, i, m⟩ x X => ?_, fun h => ?_⟩
  · obtain ⟨β, l, o, p, -⟩ := Flip.exists_narrow n M one_pos
    set φ := Test.mirror (Test.translate ((Window.sym M).point x) β) with hφ
    replace l : φ.level ∣ M := (Test.level_mirror_dvd _).trans (Test.level_translate_dvd l (mem x))
    have inv {u} (m : u ∈ c.mirror.group M (c.flip M t)) (k : finite u ∈ lattice _ (M : ℚ)⁻¹) := sum ((Test.level_mirror_dvd _).trans (Test.level_translate_dvd l k))
    have S := ((sum ((Test.level_mirror_dvd _).trans l)).mul_left 2).sub ((inv m i.mem).add (inv (neg_mem m) (neg_mem i.mem)))
    simp only [e, mirror_translate_add, ← sub_mul] at S
    simp only [mass_apply, integral_translate_of_map (c.mirror.map_add_measure M s' m), integral_translate_of_map (c.mirror.map_add_measure M s' (neg_mem m)),
      ← two_mul, sub_self] at S
    have nn (v) : 0 ≤ Test.mirror φ v := by rw [hφ, Test.mirror_mirror]; exact div_nonneg (add_nonneg (p _) (p _)) two_pos.le
    have := congrFun ((hasSum_zero_iff_of_nonneg fun _ => mul_nonneg (by simpa using (Complex.re_le_norm _).trans (Circle.norm_coe _).le) (nn _)).1 S) ⟨x, X⟩
    have r : (psi ((Window.sym M).point x ⬝ᵥ vec ξ.1 y) : ℂ).re = 1 := by
      have := (mul_eq_zero.1 this).resolve_right (ne_of_gt (by
        rw [hφ, Test.mirror_mirror]; exact half_pos (add_pos_of_pos_of_nonneg (by simp [o]) (p _))))
      linarith
    rw [dotProduct_comm, show (Window.sym M).point ξ = vec ξ.1 y - vec 0 (y - (Window.sym M).lift ξ.2) by rw [← vec_sub, sub_zero, sub_sub_cancel]; rfl, dotProduct_sub,
      AddChar.map_sub_eq_div, show psi _ = 1 from Circle.ext (Complex.ext r (Complex.abs_re_eq_norm.1 (by simp [r]))), psi_dotProduct, finite_vec,
      (mem_lattice_inv (NeZero.ne _)).1 (mem x) _ i]; simp
  refine ((c.mirror.isClosed_atoms (.sym M) (c.flip M t)).preimage (Continuous.prodMk_left ξ.2)).closure_subset
    ((mem_closure_iff_nhds_basis (Metric.nhds_basis_closedBall (x := ξ.1))).2 fun ε p => ?_)
  obtain ⟨β, l, o, nn, z⟩ := Flip.exists_narrow n M p
  have l' := Test.level_translate_dvd l (mem ξ)
  have E := (sum ((Test.level_mirror_dvd _).trans l')).unique ((sum ((Test.level_mirror_dvd _).trans l)).congr_fun fun x =>
    mirror_translate_of_psi (by rw [dotProduct_comm, h x x.2]) β)
  obtain ⟨ψ, k⟩ := c.exists_mass_ne_zero M T.1
  rw [← c.mass_congr M (mirror_three ψ), e] at k
  rw [e, e, mul_right_inj' (left_ne_zero_of_mul k)] at E
  obtain ⟨x, X⟩ : ∃ x : c.mirror.atoms (.sym M) (c.flip M t), Test.translate ((Window.sym M).point ξ) β ((Window.sym M).point x) ≠ 0 := not_forall.1 fun no => by
    have := le_hasSum (sum' l) 0 fun _ _ => nn _
    rw [← E, (sum' l').unique (hasSum_zero.congr_fun no)] at this; simp [o] at this; linarith
  exact ⟨x.1.1, by rw [← (Window.inCell_lift x.1.2).unique (b := ξ.2) (z _ X).2]; exact x.2, (dist_eq_norm _ _).trans_le (z _ X).1⟩

end Grand.Chain
