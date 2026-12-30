import Gln.GaussianModel.AllRanks.Chart.Tails

noncomputable section

namespace Grand

open MeasureTheory Matrix Tube Limit AtomicBall
open scoped SchwartzMap

variable {n M : ℕ} [NeZero M] {N : Window} {c : Chain n} {t T r A K : ℝ} {F G : Coord n → ℝ} {W W' : AtomicBall n N → ℝ}

namespace Tube

variable (n) in
theorem exists_dualMass_le : ∃ l C : ℕ, ∀ {M} [NeZero M] (c : Chain n), ∀ᵐ t, t ∈ c.times M → ∀ R, (c.ball (.sym M) t).ShapeLE R → (Window.sym M).size ≤ R →
    ∀ φ : 𝓢(Euc (Fin n), ℝ), |(c.ball (.sym M) t).dualMass φ| ≤ big R ^ C * Schwartz.size l φ := by
  obtain ⟨C, h⟩ := exists_meanMass_le n
  obtain ⟨l, A, o, k⟩ := exists_m_le n 0
  obtain ⟨D, hD⟩ := exists_le_big_pow A
  refine ⟨l, C + D, fun {M} _ c => ?_⟩
  filter_upwards [h (M := M) c, HodgeSignConclusion.ae_full M c] with t h f m R a b φ
  replace m := f m a.rank_eq
  have z (B : AtomicBall n (.sym M)) : |B.zeroMass φ| ≤ A * Schwartz.size l φ * HodgeSignConclusion.bellMass B.q' := by
    obtain ⟨j, f, rfl⟩ := B.exists_frame
    simpa [zeroMass, BallForms.m, BallForms.quad] using k f.toBallForms 0 (Schwartz.apply_le_size φ l)
  have p := HodgeSignConclusion.meanMass_nonneg (c.ball (.sym M) t)
  have s := Schwartz.size_nonneg l φ
  have y := big_pos R
  grw [dualMass_flip m, abs_mul, abs_of_nonneg p, z, mul_left_comm, h m R a b, hD R]
  apply le_of_eq; ring

variable (n) in
theorem exists_dual_tail_le : ∃ C : ℕ, ∀ K : ℕ, ∃ l, ∃ A > 0, ∀ {M} [NeZero M] {U : Chart n (.sym M)} {R T : ℝ} {θ : Test (Fin n) ℝ}, U.datum.Clean →
    2 * U.height ≤ R → (Window.sym M).size ≤ R → θ.level ∣ M → U.DualMisses (2 * T) θ → 0 < T → ∀ c, ∀ᵐ t, ∀ x, U.Meets c t x →
    |(c.ball (.sym M) t).mass θ.mirror - (c.ball (.sym M) t).dualMass (θ.slice 0)| ≤ A * big R ^ C * θ.seminorm l / T ^ K := by
  obtain ⟨C, h⟩ := exists_meanMass_le n
  obtain ⟨D, k⟩ := exists_tail_le n
  refine ⟨D + C, fun K => (k K).imp fun l => .imp fun A ⟨o, k⟩ => ⟨o, fun {M _ U R T θ} clean a b d miss p c => ?_⟩⟩
  filter_upwards [h (M := M) c, Chart.ae_isDual clean c, c.mass_flip M] with t h u v x m
  obtain ⟨f, u⟩ := u x m
  have q := HodgeSignConclusion.meanMass_nonneg (c.ball (.sym M) t)
  have s := θ.seminorm_nonneg l
  have y := big_pos R
  have := k (ψ := θ) ((u.shapeLE m.mem).mono a).spaced b ((u.misses m.mem miss).mono (by linarith) fun _ => id) p
  rw [← c.mass_eq_ball _ m.time (fits_sym (θ.level_mirror_dvd.trans d)), v f, c.mirror.mass_eq_ball (.sym M) (c.flip_mem M f).1 (fits_sym d),
    dualMass_flip f, ← mul_sub, abs_mul, abs_of_nonneg q, le_div_iff₀' (by positivity), mul_left_comm]
  grw [this, mul_left_comm, h f R (m.heightLE.shapeLE.mono a) b]
  apply le_of_eq; ring

omit [NeZero M] in
theorem cast_ne_zero_of_short {j} {Q : Matrix (Fin j) (Fin j) ℝ} {t} (m : M ≠ 0) (s : Spaced Q r) (p : 0 < r) (l : r * T ≤ M ^ 2) (z : t ≠ 0)
    (h : quad Q ((M : ℝ)⁻¹ • pt t) < T) : (fun i => (t i : ZMod (M ^ 2))) ≠ 0 := fun e => by
  choose u e using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun e i)
  obtain rfl : t = ((M ^ 2 : ℕ) : ℤ) • u := funext e
  rw [pt_smul, smul_smul, show (M : ℝ)⁻¹ * ((M ^ 2 : ℕ) : ℤ) = M by push_cast; field_simp, quad_smul_vec] at h
  linarith [mul_le_mul_of_nonneg_left (s u (right_ne_zero_of_smul z)) (sq_nonneg (M : ℝ)), mul_lt_mul_of_pos_left h p]

theorem cell_point {a : (Window.sym M).Cell n} (z : a ≠ 0) (φ : 𝓢(Euc (Fin n), ℝ)) (u) : Test.cell φ 0 M ((Window.sym M).point (u, a)) = 0 :=
  Test.cell_of_notMem _ fun h => z ((Window.inCell_lift a).unique (Window.inCell_zero.2 (by rwa [sub_zero] at h)))

@[simp] theorem slice_cell_zero (φ : 𝓢(Euc (Fin n), ℝ)) : (Test.cell φ 0 M).slice 0 = φ := by simp [Test.slice_cell, NeZero.ne]

theorem misses_cell (s : 0 < c.z) (h : (c.ball (.sym M) t).Spaced r) (p : 0 < r) (l : r * T ≤ M ^ 2) (φ : 𝓢(Euc (Fin n), ℝ)) :
    Misses (c.ball (.sym M) t) T (Test.cell φ 0 M) := by
  obtain ⟨j, b, k⟩ := c.exists_isBlurred s
  obtain ⟨H, one⟩ := b.primitive
  refine ⟨j, _, (k.ball_eq _ t).symm, fun u z q => cell_point (fun e => ?_) φ⟩
  have o : u.2.1 = 0 := u.2.2
  rw [FramedBall.addr_snd, o, add_zero] at e
  refine cast_ne_zero_of_short (NeZero.ne M) (h _ _ (k.ball_eq _ t).symm) p l (fun w => z (Prod.ext w (Subtype.ext o))) (by rwa [coord_eq] at q) ?_
  simpa [BlurredBall.frame, BlurredBall.flow, ← Matrix.map_mul, one] using congrArg (H.map (Window.sym M).residue *ᵥ ·) e

theorem Smooth.exists_le {ι : Type} {R : ι → ℝ} {b : ι → Box n} {F} (h : Smooth R b F) : ∃ A : ι → ℝ, Bounded R A ∧ ∀ i, ∀ x ∈ b i, |F i x| ≤ A i :=
  let ⟨_, A, a, h⟩ := h; ⟨A, a, fun i x m => by simpa [(h i x m).1] using (h i x m).2.le 0⟩

end Tube

namespace Chart

theorem misses_cell {U : Chart n (.sym M)} (k : U.datum.Clean) (l : U.height * T ≤ M ^ 2) (φ : 𝓢(Euc (Fin n), ℝ)) : U.Misses T (Test.cell φ 0 M) :=
  fun _ z q => cell_point (fun e => cast_ne_zero_of_short (NeZero.ne M) (spaced_of_lower U.box.center_le.lower) U.box.height_pos l z q
    (mulVec_injective_of_isUnit k.2 (e.trans (mulVec_zero _).symm))) φ

theorem dualMisses_cell {U : Chart n (.sym M)} (l : U.height * T ≤ M ^ 2) (φ : 𝓢(Euc (Fin n), ℝ)) : U.DualMisses T (Test.cell φ 0 M) :=
  fun _ z q u _ a => cell_point (fun e => cast_ne_zero_of_short (NeZero.ne M) (Tube.Spans.spaced_inv U.box.center_le.posDef.inv
    ((nonsing_inv_nonsing_inv _ U.box.center_le.posDef.det_pos.ne'.isUnit).symm ▸ spans_of_upper U.box.center_le.upper)) U.box.height_pos l z q
    (by rw [← a, e, zero_vecMul])) φ u

variable (U : Chart n N)

abbrev weightedDivisor (F : Coord n → ℝ) (W : AtomicBall n N → ℝ) (c : Chain n) : ℝ := U.E (fun x => F x * W (U.datum.ball x)) c

theorem ω_mul_ball (m : t ∈ c.times N.mod) (a : ℝ) (W : AtomicBall n N → ℝ) :
    U.ω (c.ball N t) * (a * W (U.datum.ball (U.coords (c.ball N t)))) = U.ω (c.ball N t) * a * W (c.ball N t) := by
  rcases eq_or_ne (U.ω (c.ball N t)) 0 with z | z
  · simp [z]
  obtain ⟨x, k⟩ := exists_meets m z
  rw [k.coords_eq, ← k.ball, mul_assoc]

theorem weightedDivisor_eq_integral (F W c) : U.weightedDivisor F W c = ∫ t in c.times N.mod, U.ω (c.ball N t) * F (U.coords (c.ball N t)) * W (c.ball N t) :=
  setIntegral_congr_fun (c.isOpen_times _).measurableSet fun _ m => U.ω_mul_ball m _ W

def Bears (W : AtomicBall n N → ℝ) : Prop :=
  ∀ c ∈ U.patch, 0 < c.z → Measurable (fun t => W (c.ball N t)) ∧ ∃ K, ∀ t x, U.Meets c t x → |W (c.ball N t)| ≤ K

theorem bears_mass {φ : Test (Fin n) ℝ} (f : N.Fits φ) : U.Bears (·.mass φ) := fun c _ s => by
  obtain ⟨k, C, h⟩ := HodgeSignConclusion.mass_le n
  exact ⟨by simpa only [c.mass_eq_ball N (mem_times_of_pos s ..) f] using c.measurable_mass N.mod φ, _, fun t x m =>
    (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.2 (by simp))).trans (h (m.heightLE.shapeLE.spaced.mono (le_max_left _ (N.size : ℝ))) (le_max_right ..) φ)⟩

theorem _root_.Grand.Tube.abs_zeroMass_le (B : AtomicBall n N) (φ : 𝓢(Euc (Fin n), ℝ)) : |B.zeroMass φ| ≤ ‖φ.toBoundedContinuousFunction‖ :=
  φ.toBoundedContinuousFunction.norm_integral_le_norm _

theorem bears_zeroMass (φ : 𝓢(Euc (Fin n), ℝ)) : U.Bears (·.zeroMass φ) := fun c _ _ => ⟨HodgeSignConclusion.measurable_zeroMass c N φ, _, fun _ _ _ => abs_zeroMass_le _ φ⟩

theorem bears_dualMass (U : Chart n (.sym M)) (φ : 𝓢(Euc (Fin n), ℝ)) : U.Bears (·.dualMass φ) := fun c m s => by
  obtain ⟨b, k⟩ := exists_isBlurred m s
  have e (t) : (c.ball (.sym M) t).dualMass φ = c.mirror.z / c.z * (c.mirror.ball (.sym M) (c.flip 1 0 - c.mirror.z / c.z * t)).zeroMass φ := by
    rw [← k.flip_eq M, HodgeSignConclusion.mirror_z_eq (inTube m) (.sym M) t, mul_div_cancel_right₀ _ s.ne']
    exact dualMass_flip ⟨mem_times_of_pos s .., t - 1, by linarith, by simp [k.ball_eq]⟩ φ
  simp only [e]
  exact ⟨((HodgeSignConclusion.measurable_zeroMass c.mirror _ φ).comp (by fun_prop)).const_mul _, _, fun _ _ _ => norm_mul_le_of_le (α := ℝ) le_rfl (abs_zeroMass_le _ φ)⟩

variable {U}

theorem Bears.integrableOn (h : U.Bears W) (k : ContinuousOn F {x | x ∈ U.box}) (c : Chain n) :
    IntegrableOn (fun t => U.ω (c.ball N t) * F (U.coords (c.ball N t)) * W (c.ball N t)) (c.times N.mod) := by
  have o := (c.isOpen_times N.mod).measurableSet
  by_cases m : c ∈ U.patch
  swap
  · exact integrableOn_zero.congr_fun (fun t l => by simp [not_not.1 (mt (exists_meets l) fun ⟨x, k⟩ => m k.patch)]) o
  rcases c.z_nonneg.eq_or_lt' with s | s
  · refine IntegrableOn.congr_fun ((integrable_indicator_iff o).1 ?_) (fun t m => U.ω_mul_ball m _ W) o
    exact ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ico).congr (.of_eq (IsSharp.integrand ⟨m, s⟩ fun x => F x * W (U.datum.ball x)).symm)
  obtain ⟨a, K, b⟩ := h c m s
  have i := U.integrableOn k c
  refine (i.norm.mul_const K).mono' (i.1.mul a.aestronglyMeasurable) (.of_forall fun t => ?_)
  rcases eq_or_ne (U.ω (c.ball N t)) 0 with z | z
  · simp [z]
  · exact norm_mul_le_of_le le_rfl ((exists_meets (mem_times_of_pos s ..) z).elim (b t))

theorem Bears.weightedDivisor_add (h : U.Bears W) (k : ContinuousOn F {x | x ∈ U.box}) (k' : ContinuousOn G {x | x ∈ U.box}) (c) :
    U.weightedDivisor (fun x => F x + G x) W c = U.weightedDivisor F W c + U.weightedDivisor G W c := by
  simp only [weightedDivisor_eq_integral, mul_add, add_mul, integral_add (h.integrableOn k c) (h.integrableOn k' c)]

theorem Bears.weightedDivisor_sub (h : U.Bears W) (h' : U.Bears W') (k : ContinuousOn F {x | x ∈ U.box}) (a c) :
    U.weightedDivisor F (fun B => a * W B - W' B) c = a * U.weightedDivisor F W c - U.weightedDivisor F W' c := by
  simp only [weightedDivisor_eq_integral, mul_sub, mul_left_comm _ a, integral_sub ((h.integrableOn k c).const_mul a) (h'.integrableOn k c), integral_const_mul]

theorem abs_weightedDivisor_le (a : ∀ x ∈ U.box, |F x| ≤ A) (h : ∀ᵐ t, ∀ x, U.Meets c t x → |W (c.ball N t)| ≤ K) : |U.weightedDivisor F W c| ≤ A * K * U.time c := by
  rw [mul_comm, ← smul_eq_mul, ← E_const, weightedDivisor_eq_integral]
  refine norm_integral_le_of_norm_le (G := ℝ) (U.integrableOn (F := fun _ => A * K) continuousOn_const c)
    ((ae_restrict_iff' (c.isOpen_times _).measurableSet).2 (h.mono fun t h m => ?_))
  rcases eq_or_ne (U.ω (c.ball N t)) 0 with z | z
  · simp [z]
  rw [mul_assoc]
  exact norm_mul_le_of_le (abs_of_nonneg (U.ω_nonneg _)).le (norm_mul_le_of_le (a _ (U.coords_mem _)) ((exists_meets m z).elim h))

namespace IsBounded

variable (P : Type) [Places n P] {ι : Type} {R T : ι → ℝ} {M : ι → ℕ} [∀ i, NeZero (M i)] {U : ∀ i, Chart n (.sym (M i))} {F : ι → Coord n → ℝ}
  {ψ : ι → Test (Fin n) ℝ} (h : IsBounded R U) (s : Smooth R (fun i => (U i).box) F)

include h s

theorem abs_dual_le : ∃ l, ∃ b : ι → ℝ, Bounded R b ∧ ∀ i (φ : 𝓢(Euc (Fin n), ℝ)) c,
    |(U i).weightedDivisor (F i) (·.dualMass φ) c| ≤ b i * Schwartz.size l φ * (U i).time c := by
  obtain ⟨l, C, k⟩ := exists_dualMass_le n
  obtain ⟨A, a, b⟩ := s.exists_le
  exact ⟨l, _, a.mul ((((Bounded.const 2).mul h.height).max h.size).big.pow C), fun i φ c => (abs_weightedDivisor_le (b i) ((k (M := M i) c).mono
    fun t k x m => k m.time _ (m.heightLE.shapeLE.mono (le_max_left ..)) (le_max_right ..) φ)).trans_eq (by ring)⟩

theorem fades_of_le {W W' : ∀ i, AtomicBall n (.sym (M i)) → ℝ} (w : ∀ i, (U i).Bears (W i)) (w' : ∀ i, (U i).Bears (W' i)) (pos : ∀ i, 0 < T i) (C : ℕ)
    (k : ∀ K : ℕ, ∃ l, ∃ A > 0, ∀ i r, 2 * (U i).height ≤ r → (Window.sym (M i)).size ≤ r → ∀ c, ∀ᵐ t, ∀ x, (U i).Meets c t x →
      |W i (c.ball _ t) - W' i (c.ball _ t)| ≤ A * big r ^ C * (ψ i).seminorm l / T i ^ K) :
    HasRapidDecayBound R T ψ (fun _ => .univ) fun i (p : P) => (U i).weightedDivisor (F i) (W i) (chain p) - (U i).weightedDivisor (F i) (W' i) (chain p) := by
  obtain ⟨B, a, b⟩ := s.exists_le
  obtain ⟨E, e, f⟩ := (h.tame_time P).size
  obtain ⟨D, hD⟩ := ((a.mul ((((Bounded.const 2).mul h.height).max h.size).big.pow C)).mul e).exists_le
  refine ⟨D, fun K => (k K).imp fun l => .imp fun A ⟨o, k⟩ => ⟨o, fun i p _ => ?_⟩⟩
  have u := abs_weightedDivisor_le (W := fun B => 1 * W i B - W' i B) (b i) (by simpa only [one_mul] using k i _ (le_max_left ..) (le_max_right ..) (chain p))
  rw [(w i).weightedDivisor_sub (w' i) (s.continuousOn i), one_mul] at u
  have := pos i
  have := (abs_nonneg _).trans (b i _ (Box.center_mem _))
  have := (ψ i).seminorm_nonneg l
  have := majorant_pos p
  have := big_pos (max (2 * (U i).height) (Window.sym (M i)).size)
  grw [u, ← hD i, show (U i).time (chain p) ≤ _ from le_of_abs_le (f i p)]
  apply le_of_eq; field_simp

variable (clean : ∀ i, (U i).datum.Clean) (pos : ∀ i, 0 < T i) (lev : ∀ i, (ψ i).level ∣ M i)

include clean pos lev

theorem fades_weightedDivisor_sub_zeroMass (m : ∀ i, (U i).Misses (2 * T i) (ψ i)) : HasRapidDecayBound R T ψ (fun _ => .univ) fun i (p : P) =>
    (U i).weightedDivisor (F i) (·.mass (ψ i)) (chain p) - (U i).weightedDivisor (F i) (·.zeroMass ((ψ i).slice 0)) (chain p) := by
  obtain ⟨C, k⟩ := exists_tail_le n
  refine h.fades_of_le P s (fun i => bears_mass _ (fits_sym (lev i))) (fun i => bears_zeroMass _ _) pos C fun K => (k K).imp fun l => .imp fun A ⟨o, k⟩ =>
    ⟨o, fun i r a b c => .of_forall fun t x e => (le_div_iff₀' (pow_pos (pos i) K)).2 ?_⟩
  exact (k (e.heightLE.shapeLE.mono a).spaced b (e.ball.symm ▸ ((m i).ball (clean i) e.mem).mono (by linarith) fun _ => id) (pos i)).trans
    (mul_le_of_le_one_right (mul_nonneg (mul_pos o (pow_pos (big_pos r) C)).le (Test.seminorm_nonneg ..)) (bellMass_le_one _))

theorem fades_weightedDivisor_sub_dualMass (m : ∀ i, (U i).DualMisses (2 * T i) (ψ i)) : HasRapidDecayBound R T ψ (fun _ => .univ) fun i (p : P) =>
    (U i).weightedDivisor (F i) (·.mass (ψ i).mirror) (chain p) - (U i).weightedDivisor (F i) (·.dualMass ((ψ i).slice 0)) (chain p) := by
  obtain ⟨C, k⟩ := exists_dual_tail_le n
  exact h.fades_of_le P s (fun i => bears_mass _ (fits_sym ((Test.level_mirror_dvd _).trans (lev i)))) (fun i => bears_dualMass _ _) pos C
    fun K => (k K).imp fun l => .imp fun A ⟨o, k⟩ => ⟨o, fun i r a b => k (clean i) a b (lev i) (m i) (pos i)⟩

end IsBounded

end Chart

end Grand
