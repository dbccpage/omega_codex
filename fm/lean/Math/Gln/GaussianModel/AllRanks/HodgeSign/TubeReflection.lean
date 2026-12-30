import Gln.GaussianModel.AllRanks.HodgeSign.BallTransform
import Gln.GaussianModel.AllRanks.HodgeSign.TubeTime
import Gln.GaussianModel.AllRanks.Limit.BoundedFamilies

namespace Grand.HodgeSignConclusion

open MeasureTheory Set Filter Tube Limit AtomicBall

variable {n M : ℕ} [NeZero M] {N : Window} {t τ R a : ℝ} {c : Chain n}

theorem isOpen_fullTimes : IsOpen (c.fullTimes M) :=
  (c.isOpen_times M).inter (isOpen_iff_mem_nhds.2 fun _ ⟨t, l, r⟩ => mem_of_superset (Ioi_mem_nhds l) fun _ h => ⟨t, h, r⟩)

theorem rank_of_full : t ∈ c.fullTimes M → (c.ball (.sym M) t).rank = n := fun ⟨a, _, l, r⟩ => (precedes (N := .sym M) a l.le).rank_eq r

theorem inTube_of_full (h : t ∈ c.fullTimes M) : c.InTube := (c.inTube_iff (.sym M)).2 ⟨t, h.1, rank_of_full h⟩

theorem inTube_of_omega : c ∈ Omega N R → c.InTube := fun ⟨t, a, b⟩ => (c.inTube_iff N).2 ⟨t, a, b.rank_eq⟩

variable (M c) in
theorem ae_full : ∀ᵐ t, t ∈ c.times M → (c.ball (.sym M) t).rank = n → t ∈ c.fullTimes M := by
  refine ae_iff.2 (Subsingleton.measure_zero (fun t h t' h' => ?_) _)
  simp only [Classical.not_imp, mem_ofPred] at h h'
  exact le_antisymm (not_lt.1 fun l => h.2.2 ⟨h.1, t', l, h'.2.1⟩) (not_lt.1 fun l => h'.2.2 ⟨h'.1, t, l, h.2.1⟩)

variable (M c) in
theorem meanMass_flip : ∀ᵐ t, t ∈ c.fullTimes M → (c.ball (.sym M) t).meanMass * (c.mirror.ball (.sym M) (c.flip M t)).meanMass = 1 := by
  set g := fun t => (c.ball (.sym M) t).meanMass * (c.mirror.ball (.sym M) (c.flip M t)).meanMass
  have m : MeasurableSet (c.fullTimes M) := isOpen_fullTimes.measurableSet
  have e (f : ℝ → ℝ) : EqOn (fun t => (c.ball (.sym M) t).meanMass * ((c.mirror.ball (.sym M) (c.flip M t)).meanMass * f (c.mirror.flip M (c.flip M t))))
    (fun t => g t * f t) (c.fullTimes M) := fun t h => by simp only [c.flip_flip M h, g, mul_assoc]
  have i : IntegrableOn (fun t : ℝ => (1 + t ^ 2)⁻¹) (c.fullTimes M) := integrable_inv_one_add_sq.integrableOn
  have := Integrable.ae_eq_of_forall_setIntegral_eq _ _ i (((c.integrableOn_fullTimes_iff M _).1 ((c.mirror.integrableOn_fullTimes_iff M _).1 i)).congr_fun
    (e fun t => (1 + t ^ 2)⁻¹) m) fun s hs _ => by
      simp only [← integral_indicator hs, indicator_mul_right]
      exact (c.mirror.integral_fullTimes M _).trans ((c.integral_fullTimes M _).trans (setIntegral_congr_fun m (e _)))
  filter_upwards [(ae_restrict_iff' m).1 this] with t h ht using (right_eq_mul₀ (by positivity)).1 (h ht)

theorem meanMass_nonneg (B : AtomicBall n N) : 0 ≤ B.meanMass := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  rw [meanMass_ball]; positivity

variable (M c) in
theorem ae_flip {p : ℝ → Prop} (h : ∀ᵐ t, p t) : ∀ᵐ t, t ∈ c.fullTimes M → p (c.flip M t) := by
  classical
  have e : (fun t => if p t then 0 else (1 : ℝ)) =ᵐ[volume.restrict (c.mirror.fullTimes M)] 0 := ae_restrict_of_ae (h.mono fun t h => by simp [h])
  have := (integral_eq_zero_iff_of_nonneg (fun t => mul_nonneg (meanMass_nonneg _) (by positivity))
    ((c.integrableOn_fullTimes_iff M _).1 ((integrable_zero ..).congr e.symm))).1 ((c.integral_fullTimes M _).symm.trans (integral_eq_zero_of_ae e))
  filter_upwards [ae_imp_of_ae_restrict this, meanMass_flip M c] with t a b h
  simpa [left_ne_zero_of_mul_eq_one (b h)] using a h

theorem exists_blurred (h : c.InTube) (s : 0 < c.z) : ∃ b : BlurredBall n n, c.IsSmoothedChain b := by
  obtain ⟨j, b, hb⟩ := c.exists_isBlurred s
  obtain ⟨t, -, r⟩ := (c.inTube_iff (.sym 1)).1 h
  obtain rfl : j = n := by rwa [hb.ball_eq] at r
  exact ⟨b, hb⟩

variable (M) in
theorem exists_frames (h : c.InTube) (s : 0 < c.z) (t) : ∃ f f' : FramedBall n (.sym M) n,
    c.ball _ t = f.ball ∧ c.mirror.ball _ (c.flip M t) = f'.ball ∧ f.tors = ⊥ ∧ f'.tors = ⊥ ∧ f'.Q * f.Q = 1 := by
  obtain ⟨b, hb⟩ := exists_blurred h s
  obtain ⟨b', hb', -, e⟩ := hb.exists_mirror
  rw [hb.flip_eq M, ← hb.flip_eq 1]
  exact ⟨_, _, hb.ball_eq _ _, hb'.ball_eq _ _, rfl, rfl, Q_mul_Q (e t)⟩

theorem mirror_z_eq (h : c.InTube) (N t) : c.mirror.z = (c.ball N t).meanMass * c.z := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · rw [s, (c.mirror_z_eq_zero h).2 s, mul_zero]
  obtain ⟨b, hb⟩ := exists_blurred h s
  simp [hb.mirror_z, hb.ball_eq, meanMass_ball, BlurredBall.frame, BlurredBall.flow, det_block_flow, div_eq_inv_mul]

theorem mirror_z_pos (h : c.InTube) (s : 0 < c.z) : 0 < c.mirror.z := c.mirror.z_nonneg.lt_of_ne' (mt (c.mirror_z_eq_zero h).1 s.ne')

theorem shapeLE_flip_of_pos (s : 0 < c.z) (h : (c.ball (.sym M) t).ShapeLE R) : (c.mirror.ball (.sym M) (c.flip M t)).ShapeLE R := by
  obtain ⟨f, f', a, b, -, -, e⟩ := exists_frames M ((c.inTube_iff (.sym M)).2 ⟨t, mem_times_of_pos s _ _, h.rank_eq⟩) s t
  rw [a, ← f.ball_coords, Datum.shapeLE_ball _ f.proper] at h
  rw [b, ← f'.ball_coords, Datum.shapeLE_ball _ f'.proper]
  obtain ⟨⟨γ, δ, u, v⟩, h⟩ := h
  refine ⟨⟨δ.transpose, γ.transpose, by simpa using congr(($u).transpose), by simpa using congr(($v).transpose)⟩, shapeLE_of_inverse h (f'.proper.toValid.act _) ?_⟩
  have u' : (ofInt δ).transpose * (ofInt γ).transpose = 1 := by rw [← Matrix.transpose_mul, ← ofInt_mul, u]; simp
  have v' : ofInt δ * ofInt γ = 1 := by rw [← ofInt_mul, v, ofInt_one]
  simp only [Coord.Q_act, BallForms.coords_Q]
  change ofInt δ * _ * (ofInt δ).transpose * _ = 1
  linear_combination (norm := noncomm_ring) ofInt δ * f'.Q * u' * (f.Q * ofInt γ) + ofInt δ * e * ofInt γ + v'

variable (M) in
theorem points_flip (s : c.z = 0) : ∀ᵐ t, t ∈ c.fullTimes M → (c.mirror.ball (.sym M) (c.flip M t)).points = annihilator (c.ball (.sym M) t).points := by
  filter_upwards [c.atoms_flip M s] with t e h
  ext ξ
  rw [c.mirror.points_ball (.sym M) ((c.mirror_z_eq_zero (inTube_of_full h)).2 s) (c.flip_mem M h).1, c.points_ball (.sym M) s h.1, e h]
  exact forall₂_congr fun _ _ => psi_eq_one_iff

theorem isSharp_flip (s : c.z = 0) (h : t ∈ c.fullTimes M) : (c.mirror.ball (.sym M) (c.flip M t)).IsSharp :=
  isSharp_of_z ((c.mirror_z_eq_zero (inTube_of_full h)).2 s) _ _

variable (M) in
theorem ball_flip (s : c.z = 0) : ∀ᵐ t, t ∈ c.fullTimes M → dual (c.ball (.sym M) t) = c.mirror.ball (.sym M) (c.flip M t) := by
  filter_upwards [points_flip M s] with t e h using by rw [dual, ← e h, (isSharp_flip s h).sharp_points]

theorem total_full {F : AtomicBall n (.sym M) → ℝ} (hF : ∀ B, B.rank ≠ n → F B = 0) : c.total (.sym M) F = ∫ t in c.fullTimes M, F (c.ball _ t) := by
  rw [Chain.total, hF 0 (by simpa using c.dim_ne_zero.symm), ← integral_indicator isOpen_fullTimes.measurableSet]
  refine integral_congr_ae ((ae_full M c).mono fun t h => ?_)
  by_cases f : t ∈ c.fullTimes M
  · simp [f, f.1]
  · simpa [f] using fun a => hF _ (mt (h a) f)

theorem total_mirror (s : c.z = 0) {F F' : AtomicBall n (.sym M) → ℝ} (hF : ∀ B, B.rank ≠ n → F B = 0) (hF' : ∀ B, B.rank ≠ n → F' B = 0)
    (h : ∀ B B', B.IsSharp → B'.IsSharp → B.rank = n → B'.rank = n → dual B = B' → dual B' = B → F B = B.density * F' B') :
    c.mirror.total (.sym M) F' = c.total (.sym M) F := by
  rw [total_full hF, total_full hF', c.integral_fullTimes]
  rcases (c.fullTimes M).eq_empty_or_nonempty with e | ⟨τ, m⟩
  · simp [e]
  refine setIntegral_congr_ae isOpen_fullTimes.measurableSet ?_
  filter_upwards [ball_flip M s, ae_flip M c (ball_flip M ((c.mirror_z_eq_zero (inTube_of_full m)).2 s))] with t a b f
  rw [meanMass_sharp (isSharp_of_z s _ _) (rank_of_full f), h _ _ (isSharp_of_z s _ _) (isSharp_flip s f) (rank_of_full f) (rank_of_full (c.flip_mem M f)) (a f)]
  rw [b f (c.flip_mem M f), c.flip_flip M f, c.mirror_mirror]

variable (M c) in
theorem density_flip : ∀ᵐ t, t ∈ c.fullTimes M → (c.mirror.ball (.sym M) (c.flip M t)).density = (c.ball (.sym M) t).density⁻¹ := by
  filter_upwards [meanMass_flip M c] with t e h
  rcases c.z_nonneg.eq_or_lt' with s | s
  · rw [← meanMass_sharp (isSharp_of_z s _ _) (rank_of_full h), ← meanMass_sharp (isSharp_flip s h) (rank_of_full (c.flip_mem M h))]
    exact eq_inv_of_mul_eq_one_right (e h)
  obtain ⟨f, f', a, b, u, v, e⟩ := exists_frames M (inTube_of_full h) s t
  simp [a, b, density_ball, u, v, Coord.density, ← Matrix.inv_eq_left_inv e]

variable (n) in
theorem shapeLE_flip : ∃ C : ℕ, ∀ (M : ℕ) [NeZero M] (c : Chain n) (R : ℝ), M ≤ R → ∀ᵐ t, t ∈ c.fullTimes M → (c.ball (.sym M) t).ShapeLE R →
    (c.mirror.ball (.sym M) (c.flip M t)).ShapeLE (big R ^ C) := by
  obtain ⟨k, hk⟩ := AtomicBall.exists_shapeLE n
  refine (((((Bounded.self.pow 4).mul .self).max .self).big.pow k).max (.self (R := fun R : ℝ => R))).exists_le.imp fun C l M _ c R le => ?_
  rcases c.z_nonneg.eq_or_lt' with s | s
  · filter_upwards [points_flip M s] with t e f h
    obtain ⟨a, b⟩ := minima_dual (isSharp_of_z s _ _) (isSharp_flip s f) (e f) h
    exact (hk _ _ _ (two_le_big _) (.inl ⟨a.mono (le_sup_right.trans (le_big _)), (b.mono (by gcongr; exact h.one_le.trans' zero_le_one)).mono ((le_max_left (R ^ 4 * R) R).trans (le_big _))⟩)).mono (le_sup_left.trans (l R))
  · exact .of_forall fun t _ h => (shapeLE_flip_of_pos s h).mono (le_sup_right.trans (l R))

variable (n) in
theorem le_meanMass : ∃ C : ℕ, ∀ N (c : Chain n) R, ∀ t ∈ heights N R c, 1 ≤ big R ^ C * (c.ball N t).meanMass := by
  refine ((Bounded.const ((n + n).factorial : ℝ)).mul (((Bounded.const 2).mul (.self (R := fun R : ℝ => R))).pow (n + n))).exists_le.imp fun C l N c R t m => ?_
  have p : 0 < (c.ball N t).meanMass := by
    rcases c.z_nonneg.eq_or_lt' with s | s
    · exact meanMass_sharp (isSharp_of_z s _ _) m.2.rank_eq ▸ density_pos m.2.rank_eq
    · exact pos_of_mul_pos_left (mirror_z_eq (inTube_of_omega ⟨t, m⟩) N t ▸ mirror_z_pos (inTube_of_omega ⟨t, m⟩) s) s.le
  obtain ⟨f, e, h⟩ := m.2
  grw [← l R, ← sqrt_det_block_le h]
  rw [← e, meanMass_ball] at p ⊢
  rw [mul_div_cancel₀ _ (div_ne_zero_iff.1 p.ne').2]
  exact mod_cast Nat.card_pos

variable (n) in
theorem z_le_mirror : ∃ C : ℕ, ∀ N R, ∀ c ∈ Omega (n := n) N R, c.z ≤ big R ^ C * c.mirror.z := (le_meanMass n).imp fun C h N R c ⟨t, m⟩ => by
  rw [mirror_z_eq (inTube_of_omega ⟨t, m⟩) N t, ← mul_assoc]
  exact le_mul_of_one_le_left c.z_nonneg (h N c R t m)

theorem move_le_of_blur {B : AtomicBall n N} (h : B.ShapeLE R) (b : ¬B.BlurLE R) (h' : (B.move a).ShapeLE R) : a ≤ ((R ^ (n + 1)) ^ (n + 2)) ^ 2 := by
  rcases le_total a 0 with p | p
  · exact p.trans (sq_nonneg _)
  obtain ⟨f, rfl, h⟩ := h
  obtain ⟨w, b⟩ := not_forall.1 b
  have o := h.one_le
  have l : R ≤ R ^ (n + 1) := le_self_pow₀ o n.succ_ne_zero
  have s : 1 ≤ Real.exp (2 * a) := Real.one_le_exp (by linarith)
  have pr := f.proper.flow (Real.exp_pos (2 * a))
  rw [← f.ball_coords, Datum.move_ball _ f.proper, Datum.shapeLE_ball _ pr] at h'
  obtain ⟨γ, h'⟩ := h'
  have := flow_le_of_blur (w := w) (h.mono (l.trans (le_self_pow₀ (n := n + 2) (o.trans l) (by simp))))
    ((le_mul_of_one_le_left (dot_nonneg w) o).trans_lt (by simpa using b)) s (Coord.lower_of_density pr.posDef (o.trans l)
      (fun t => (h.flow_le s t).trans ((h.mono l).upper t)) (le_trans (by simpa using h'.density_le) (pow_le_pow_right₀ o n.le_succ)))
  linarith [Real.add_one_le_exp (2 * a)]

variable (n M) in
theorem stay_le : ∃ C : ℕ, ∀ R (c : Chain n), stay (.sym M) R c ≤ big R ^ C * (c.z + stay (.sym M) (big R ^ C) c.mirror) := by
  classical
  obtain ⟨k, hk⟩ := shapeLE_flip n
  obtain ⟨m, hm⟩ := le_meanMass n
  have b : Bounded (fun R : ℝ => R) fun R => R := .self
  refine ((((b.max (.const (M : ℝ))).big.pow k).max b).max ((b.big.pow m).max (((b.pow (n + 1)).pow (n + 2)).pow 2))).exists_le.imp fun C l R c => ?_
  obtain ⟨⟨l₁, l₂⟩, l₃, l₄⟩ := by simpa only [max_le_iff] using l R
  have p := (pow_pos (big_pos R) C).le
  generalize big R ^ C = K at *
  let g := (heights (.sym M) K c.mirror).indicator fun _ => (1 : ℝ)
  have ig : Integrable g := (integrable_indicator_iff measurableSet_heights).2 (integrableOn_const volume_heights)
  have g0 (t) : 0 ≤ g t := indicator_nonneg (by simp) t
  have A : volume {t ∈ heights (.sym M) R c | t ∈ c.fullTimes M ∧ c.flip M t ∈ heights (.sym M) K c.mirror} ≤ .ofReal (K * stay (.sym M) K c.mirror) := by
    refine (((((c.integrableOn_fullTimes_iff M g).1 ig.integrableOn).integrable_indicator isOpen_fullTimes.measurableSet).const_mul K).measure_le_integral
      (.of_forall fun t => mul_nonneg p (indicator_nonneg (fun _ _ => mul_nonneg (meanMass_nonneg _) (g0 _)) t)) fun t h => ?_).trans ?_
    · simpa [g, h.2] using (hm _ c R t h.1).trans (mul_le_mul_of_nonneg_right l₃ (meanMass_nonneg _))
    · grw [integral_const_mul, integral_indicator isOpen_fullTimes.measurableSet, ← c.integral_fullTimes, setIntegral_le_integral ig (.of_forall g0)]
      simp [g, measurableSet_heights, stay_eq]
  have B : volume {t ∈ heights (.sym M) R c | 0 < c.z ∧ ¬(c.mirror.ball (.sym M) (c.flip M t)).BlurLE R} ≤ .ofReal (K * c.z) := by
    have key {t t'} (h : t ∈ heights (.sym M) R c) (h' : t' ∈ heights (.sym M) R c) (s : 0 < c.z) (b : ¬(c.mirror.ball (.sym M) (c.flip M t)).BlurLE R) :
        t - t' ≤ K * c.z := by
      obtain ⟨_, hb⟩ := exists_blurred (inTube_of_omega ⟨t, h⟩) s
      refine (div_le_iff₀ s).1 ((move_le_of_blur (shapeLE_flip_of_pos s h.2.shapeLE) b ?_).trans l₄)
      convert shapeLE_flip_of_pos s h'.2.shapeLE using 1
      rw [move_ball_eq, hb.flip_eq M t, hb.flip_eq M t']
      congr 1; ring
    exact (Real.volume_le_diam _).trans (Metric.ediam_le_of_forall_dist_le fun t h t' h' => abs_sub_le_iff.2 ⟨key h.1 h'.1 h.2.1 h.2.2, key h'.1 h.1 h.2.1 h'.2.2⟩)
  rw [stay_eq, mul_add]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg p c.z_nonneg) (mul_nonneg p stay_nonneg)) ?_
  grw [ENNReal.ofReal_add (mul_nonneg p c.z_nonneg) (mul_nonneg p stay_nonneg), ← A, ← B, ← measure_union_le]
  refine measure_mono_ae ?_
  filter_upwards [ae_full M c, hk M c _ (le_max_right R _)] with t f sh h
  have f := f h.1 h.2.rank_eq
  by_cases b : (c.mirror.ball (.sym M) (c.flip M t)).BlurLE R
  · exact .inr ⟨h, f, (c.flip_mem M f).1, ((sh f (h.2.shapeLE.mono le_sup_left)).mono l₁).heightLE (b.mono l₂)⟩
  · exact .inl ⟨h, c.z_nonneg.lt_of_ne' fun s => b ((isSharp_flip s f).blurLE (zero_le_one.trans h.2.one_le)), b⟩

variable (n M) in
theorem stay_mirror_le : ∃ C : ℕ, ∀ R (c : Chain n), stay (.sym M) R c.mirror ≤ big R ^ C * (c.z + stay (.sym M) (big R ^ C) c) := by
  obtain ⟨k, hk⟩ := stay_le n M
  obtain ⟨m, hm⟩ := z_le_mirror n
  refine ⟨k + m, fun R c => ?_⟩
  have p := big_pos R
  by_cases h : c.mirror ∈ Omega (.sym M) R
  · grw [hk R c.mirror, hm _ R _ h, c.mirror_mirror, stay_mono (big_pow_le R (k.le_add_right m))]
    have := le_mul_of_one_le_left (stay_nonneg (N := .sym M) (R := big R ^ (k + m)) (c := c)) (one_le_pow₀ (n := m) (one_le_big R))
    linear_combination big R ^ k * this
  · exact (stay_eq_zero h).trans_le (mul_nonneg (by positivity) (add_nonneg c.z_nonneg stay_nonneg))

end Grand.HodgeSignConclusion
