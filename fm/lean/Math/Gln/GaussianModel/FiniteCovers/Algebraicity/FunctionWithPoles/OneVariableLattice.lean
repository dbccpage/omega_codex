import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.PoleMarking

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Poles
open Carrier Model Index Set

variable {I : Index} {X : Primes} {A R : Carrier I} {L : MarkedPrimeParameters I X} (D : Poles L) (T : Theory I X) {a u v v' : I.K} (ha : 0 < a)

theorem gain_zero (w : A.Widths) (ξ Y) : T.gain (D.base le_rfl w) ξ Y = 0 := by simp [Pretheory.gain]

theorem gain_line (ξ Y) : T.gain (D.line ha) ξ Y = a * T.gain L.B (ξ + a.log) Y + (100 * a)⁻¹ * T.rk.dim Y := by
  have e₁ (p γ δ) : T.fit (twistMark _ ha.le) p γ δ Y = T.rk.dim Y :=
    (T.meanRankEq γ δ (Z := T.hat Y) (by simp)).trans (T.dim_hat ..)
  have e₂ (p γ δ) : T.fit (legMark _ ha.le) p γ δ Y = T.fit (legMark _ zero_le_one) p γ δ Y := by
    rw [T.fit_eq_dim_mrk_fits, T.fit_eq_dim_mrk_fits]; congr 1; ext; simp [T.mem_fits, cong_leg]
  have e₃ (b γ) : L.B.mark b γ = legMark _ zero_le_one := rfl
  have := X.card_pos I
  simp only [Pretheory.gain, Fintype.sum_bool, base_mark, cond, e₁, e₂, e₃, Family.mean_const, legMark_up, legMark_down,
    twistMark_up, twistMark_down, zero_add, add_zero, K.log_one, one_mul, ← mul_sub, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, base_primes, Marking.dvd_primes, Fintype.card_unique, Nat.cast_one]
  field

theorem ht_leg (w ξ) (e : v + (100 * a)⁻¹ = a * u) : T.Ht ξ (T.piece L.B w (ξ + a.log) u)
    (T.gain (D.line ha) ξ (T.piece L.B w (ξ + a.log) u) + v * T.rk.dim (T.piece L.B w (ξ + a.log) u) - a * T.h0 L.B w u) := by
  refine ((T.ht_unit ha).1 (T.ht_piece L.B w _ u)).mono (le_of_eq ?_)
  rw [gain_line, Pretheory.height, eq_sub_of_add_eq e]; ring

theorem h0_line (w) (e : v + (100 * a)⁻¹ = a * u) : T.h0 (D.line ha) w v = a * T.h0 L.B w u := by
  refine le_antisymm ?_ (by linarith [T.le_h0 (D.line ha) v (T.piece_le L.B w _ u) (D.ht_leg T ha w 0 e)])
  have := T.le_h0 L.B u (T.piece_le (D.line ha) w 0 v)
    ((T.ht_unit ha).2 ((T.ht_piece (D.line ha) w 0 v).mono (mul_div_cancel₀ _ ha.ne').ge))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this ha.le)
  rw [mul_add, mul_sub, mul_div_cancel₀ _ ha.ne', Pretheory.height, gain_line, ← mul_assoc, ← e]; ring

theorem h1_line (w) (e : v + (100 * a)⁻¹ = a * u) : T.h1 (D.line ha) w v = a * T.h1 L.B w u := by
  have := T.gain_box L.B w (0 + a.log)
  simp only [Pretheory.h1, D.h0_line T ha w e, ← this]
  simp only [Pretheory.degree, gain_line, base_width, Marking.dvd_width, eq_sub_of_add_eq e]; ring

theorem leg_le_line (w ξ) (lt : a * u < v + (100 * a)⁻¹) : T.piece L.B w (ξ + a.log) u ≤ T.piece (D.line ha) w ξ v := by
  have e := sub_add_cancel (a * u) (100 * a)⁻¹
  have := T.stable (D.line ha) (a * u - (100 * a)⁻¹) (v - (a * u - (100 * a)⁻¹)) (T.piece_le L.B w _ u) (D.ht_leg T ha w ξ e)
  rw [add_sub_cancel, D.h0_line T ha w e] at this
  exact T.le_iff_gap.2 (nonpos_of_mul_nonpos_right (a := v - (a * u - (100 * a)⁻¹)) (by linarith) (by linarith))

theorem line_le_leg (w ξ) (lt : v + (100 * a)⁻¹ < a * u) : T.piece (D.line ha) w ξ v ≤ T.piece L.B w (ξ + a.log) u := by
  have e := sub_add_cancel (a * u) (100 * a)⁻¹
  have := T.stable' (D.line ha) (a * u - (100 * a)⁻¹) (a * u - (100 * a)⁻¹ - v) (T.piece_le L.B w _ u) (D.ht_leg T ha w ξ e)
  rw [sub_sub_cancel, D.h0_line T ha w e] at this
  exact T.le_iff_gap.2 (nonpos_of_mul_nonpos_right (a := a * u - (100 * a)⁻¹ - v) (by linarith) (by linarith))

structure Bounds (μ : I.K) : Prop where
  pos : 0 < μ
  h1_le {w} : w ∈ Icc L.w (2 * L.w) → T.h1 (D.line ha) w 0 ≤ μ
  corank_le {w v} (ξ) : w ∈ Icc L.w (2 * L.w) → 0 ≤ v → T.corank (D.line ha) w ξ v ≤ μ
  corank_neg {w} (ξ) : w ∈ Icc L.w (2 * L.w) → ∃ v < 0, T.corank (D.line ha) w ξ v ≤ 2 * μ
  h1_sub {w w' v} : L.w ≤ w → w ≤ w' → w' ≤ 2 * L.w → 0 ≤ v →
    |T.h1 (D.line ha) w v - T.h1 (D.line ha) w' v| ≤ μ * ((w' - w) / L.w)
  gap_le {w w' v} (ξ) : L.w ≤ w → w ≤ w' → w' ≤ 2 * L.w → 0 ≤ v →
    T.rk.gap (T.gen.β w') (T.gen.β w ⊔ T.piece (D.line ha) w' ξ v) ≤ μ * ((w' - w) / L.w)

theorem bounds (E : L.Efficient T) (one : 1 ≤ a) (le : 200 * a ^ 2 ≤ L.P) : D.Bounds T ha (200 * a ^ 2 * L.ℓ) := by
  have hℓ := L.ℓ_pos; have hw := L.w_pos
  have low : L.P⁻¹ ≤ (200 * a ^ 2)⁻¹ := inv_anti₀ (by positivity) le
  have lt {v} (h : 0 ≤ v) : a * (200 * a ^ 2)⁻¹ < v + (100 * a)⁻¹ := by field_simp; nlinarith
  have level {v} (h : 0 ≤ v) : ∃ u, v + (100 * a)⁻¹ = a * u ∧ L.P⁻¹ ≤ u :=
    ⟨_, (mul_div_cancel₀ _ ha.ne').symm, low.trans ((le_div_iff₀' ha).2 (lt h).le)⟩
  have top {w} (h : w ∈ Icc L.w (2 * L.w)) : T.h1 (D.line ha) w (-(200 * a)⁻¹) ≤ a * L.ℓ := by
    rw [D.h1_line T ha w (u := (200 * a ^ 2)⁻¹) (by field)]
    gcongr; exact (T.h1_anti _ _ low).trans (E.h1_le ⟨by linarith [h.1], h.2⟩)
  have big : a * L.ℓ ≤ 200 * a ^ 2 * L.ℓ := by gcongr; nlinarith
  refine ⟨by positivity, fun h => ((T.h1_anti _ _ (neg_nonpos.2 (by positivity))).trans (top h)).trans big,
    fun {w v} ξ h hv => ?_, fun {w} ξ h => ⟨-(400 * a)⁻¹, by simpa, ?_⟩, fun {w w' v} h₁ h₂ h₃ hv => ?_, fun {w w' v} ξ h₁ h₂ h₃ hv => ?_⟩
  · have : (200 * a)⁻¹ * T.corank (D.line ha) w ξ v ≤ a * L.ℓ := by
      linarith [T.h1_convex (D.line ha) w ξ v (-(200 * a)⁻¹), top h, T.h1_nonneg (D.line ha) w v,
        mul_nonneg hv (T.corank_nonneg (D.line ha) w ξ v)]
    linarith [(inv_mul_le_iff₀ (by positivity)).1 this]
  · have : (400 * a)⁻¹ * T.corank (D.line ha) w ξ (-(400 * a)⁻¹) ≤ a * L.ℓ := by
      linear_combination T.h1_convex (D.line ha) w ξ (-(400 * a)⁻¹) (-(200 * a)⁻¹) + top h + T.h1_nonneg (D.line ha) w (-(400 * a)⁻¹)
    linarith [(inv_mul_le_iff₀ (by positivity)).1 this]
  · obtain ⟨u, e, hu⟩ := level hv
    have : |T.h1 L.B w u - T.h1 L.B w' u| ≤ L.ℓ * (w' - w) / L.w := abs_sub_le_iff.2
      ⟨by linarith [E.h1_le_add (by linarith) h₂ h₃ hu], by linarith [E.h1_anti (by linarith) h₂ h₃ hu]⟩
    have pos := sub_nonneg.2 h₂
    rw [D.h1_line T ha _ e, D.h1_line T ha _ e, ← mul_sub, abs_mul, abs_of_pos ha]
    grw [this, ← big]; exact le_of_eq (by ring)
  · have := E.bezout (N := 1) (w := w) (ξ + a.log) one_ne_zero (by linarith) (by simpa) h₃ low
    rw [one_smul, inv_inv] at this
    grw [← D.leg_le_line T ha w' ξ (lt hv), this]; exact le_of_eq (by ring)

def Obeys (q : I.P) (γ : X.G) (b : I.K) (r : T.loc.E (int I)) (x : T.loc.E D.Vars) : Prop :=
  x - D.pole q γ x ∈ T.O b ∧ ∃ z, D.k q x - r = q.ofSize L.m • z

variable (g : R.Hom D.Res) (w : R.Widths) {q : I.P}

theorem mem_fits_sub {γ Y x} : x ∈ T.fits ((D.sub ha).mark none γ) q Y ↔ x ∈ T.hat Y ∧ D.Obeys T q γ (share a) 0 x := by
  rw [(D.block_sub ha).mem_fits, Obeys, sub_zero, ← D.cong_pole ha]; rfl

theorem mem_fits_total {γ Y r x} : couple r x ∈ T.fits ((D.total ha g w).mark none γ) q Y ↔
    couple r x ∈ T.hat Y ∧ r ∈ T.O (share a) ∧ D.Obeys T q γ (share a) (D.res q (g r)) x := by
  rw [(D.block_total ha g w).mem_fits]; simp [Obeys, Mark.cong_extend, cong_pole, and_assoc]

theorem obeys_of_mem {γ b x} (h : x ∈ T.O b) (k : D.k q x = 0) : D.Obeys T q γ b 0 x :=
  ⟨sub_mem h (T.app_mem_O _ h), 0, by rw [k]; simp⟩

theorem k_le (hq : q ∈ D.Q) (t ξ) (lt : v + D.step a < v') :
    (T.piece (D.total ha g w) t ξ v).map ((D.k q).comp (.snd _ _)) ≤ T.piece (D.line ha) (L.w + L.m + t) ξ v' := by
  classical
  have B := D.block_total ha g w
  have m := (D.maps_base ha.le D.widths 0 (D.k q)).comp (D.maps_snd ha g w)
  rw [one_mul] at m
  obtain ⟨H₁, H₂, e, h₁, h₂, he, le, k⟩ := B.leave m (T.ht_piece (D.total ha g w) t ξ v) (T.ht_piece (D.line ha) (L.w + L.m + t) ξ v')
  have l₁ := T.le_h0 (D.total ha g w) v (Noise.pull_le.trans (T.piece_le (D.total ha g w) t ξ v)) h₁
  have l₂ := T.le_h0 (D.line ha) v' (sup_le (Noise.map_le_iff.2 fun x h => by
    have := T.piece_le _ _ _ _ h
    simp_all [box_eq]) (T.piece_le ..)) h₂
  simp only [Pretheory.height] at le
  generalize T.piece (D.total ha g w) t ξ v = Y at *
  generalize T.piece (D.line ha) (L.w + L.m + t) ξ v' = Z at *
  set f := (D.k q).comp (.snd R _)
  have : D.Q.family.mean e ≤ T.rk.gap (Y.map f) Z / D.Q.card.val := by
    refine (Family.mean_mono _ (g := fun p => if p = q then T.rk.gap (Y.map f) Z else 0) fun p hp => ?_).trans (D.mean_ite hq _).le
    refine le_of_mul_le_mul_left ((k p).trans ((Finset.sum_le_card_nsmul _ _ _ fun γ _ => ?_).trans (nsmul_eq_mul ..).le)) (X.card_pos I)
    split_ifs with ne
    · refine (sub_le_self _ (mul_nonneg (sub_nonneg.2 B.lt.le) (Rank.gap_nonneg ..))).trans (le_trans ?_
        (T.gap_map_hat_le p γ (ξ + (D.depth a).log - D.Q.logCard) ..))
      exact Rank.gap_mono _ (Noise.map_mono fun _ h => (T.mem_fits.1 h).1) le_rfl
    · refine sub_nonpos.2 ((Rank.gap_mono _ (Noise.map_le_iff.2 fun x h => ?_) le_rfl).trans (T.gap_deep_hat _ _ _ B.nonneg B.lt.le ..).le)
      obtain ⟨r, x, rfl⟩ := exists_couple x
      obtain ⟨h, -, o, -⟩ := (D.mem_fits_total T ha g w).1 h
      refine T.mem_deep.2 ⟨T.hat_map le_sup_left (Noise.app_mem_map f h), ?_⟩
      simpa [f, D.res_only_of_ne hq (D.Q.mem_family.1 hp) (Ne.symm ne)] using T.app_mem_O (D.k q) o
  have := mul_le_mul_of_nonneg_left this B.pos.le
  refine T.le_iff_gap.2 (nonpos_of_mul_nonpos_right ?_ (sub_pos.2 lt))
  have e₁ := T.rk.gap_map_eq Y Z f
  have e₂ : T.rk.gap (Y.map f) Z = _ - _ := rfl
  rw [step]
  linear_combination le + l₁ + l₂ + this + v' * e₂ - v * e₁

theorem map_line_le {f : (int I).Hom D.Vars} {t t'} (ξ) (box : (T.gen.β t').map f ≤ T.gen.box D.widths t) (e : I.P → I.K)
    (he : Internal e) (h : ∀ q ∈ D.Q, e q = 1 ∨ e q = 0 ∧ ∀ x : T.loc.E (int I), D.k q (f x) = 0)
    (lt : v + D.depth a * D.Q.family.mean e < v') : (T.piece (D.line ha) t' ξ v).map f ≤ T.piece (D.sub ha) t ξ v' := by
  set Y := T.piece (D.line ha) t' ξ v
  set Z := T.piece (D.sub ha) t ξ v'
  obtain ⟨H₁, H₂, h₁, h₂, le⟩ := (D.block_sub ha).enter (D.maps_base ha.le 0 D.widths f) (T.ht_piece (D.line ha) t' ξ v)
    (T.ht_piece (D.sub ha) t ξ v') (fun q => e q * T.rk.gap (Y.map f) Z) (by fun_prop) fun q hq => by
      refine (Finset.sum_le_card_nsmul _ _ _ fun γ _ => ?_).trans (nsmul_eq_mul ..).le
      obtain h | ⟨h, k⟩ := h q hq
      · rw [h, one_mul]
        exact (Rank.gap_mono _ (Noise.map_mono T.deep_le) le_sup_right).trans (T.gap_map_hat_le ..)
      · rw [h, zero_mul]
        refine (Rank.gap_of_le _ (Noise.map_le_iff.2 fun x m => Noise.mem_sup_left ((D.mem_fits_sub T ha).2 ?_))).le
        exact (T.mem_deep.1 m).imp (fun m => T.hat_map le_sup_left (Noise.app_mem_map f m))
          fun m => D.obeys_of_mem T (T.app_mem_O f m) (k x)
  have l₁ := T.le_h0 (D.line ha) v (Noise.pull_le.trans (T.piece_le ..)) h₁
  have l₂ := T.le_h0 (D.sub ha) v' (sup_le ((Noise.map_mono (by simpa using T.piece_le (D.line ha) t' ξ v)).trans box) (T.piece_le ..)) h₂
  simp (disch := fun_prop) only [Pretheory.height, D.Q.family.mean_linear] at le
  refine T.le_iff_gap.2 (nonpos_of_mul_nonpos_right ?_ (sub_pos.2 lt))
  have e₁ := T.rk.gap_map_eq Y Z f
  have e₂ : T.rk.gap (Y.map f) Z = _ - _ := rfl
  linear_combination le + l₁ + l₂ + v' * e₂ - v * e₁

theorem map_inY_piece_le_piece (σ t ξ) (lt : v < v') : (T.piece (D.line ha) (L.w + t) ξ v).map (D.inY σ) ≤ T.piece (D.sub ha) t ξ v' :=
  D.map_line_le T ha ξ (D.map_inY_le_box ..) (fun _ => 0) (by fun_prop) (by simp) (by simpa)

open Classical in
theorem map_inK_piece_le_piece (hq : q ∈ D.Q) (t ξ) (lt : v + D.step a < v') :
    (T.piece (D.line ha) (L.w + L.m + t) ξ v).map (D.inK q) ≤ T.piece (D.sub ha) t ξ v' :=
  D.map_line_le T ha ξ (D.map_inK_le_box ..) (fun p => if p = q then 1 else 0) (by fun_prop)
    (fun p hp => by by_cases h : p = q <;> simp [h, D.res_only_of_ne hp hq]) (by rwa [D.mean_ite hq, mul_one_div])

theorem conj_le (t ξ) (lt : v < v') : ((T.piece (D.line ha) (L.w + t) ξ v).conj X).map (.inl _ _) ≤ T.piece (D.sub ha) t ξ v' := by
  rw [Noise.conj_eq_sup]
  refine Finset.sup_induction (p := fun Y : T.gen.Noise _ => Y.map _ ≤ _) (by simp)
    (fun _ h _ k => Noise.map_sup.trans_le (sup_le h k)) fun σ _ => le_trans ?_ (D.map_inY_piece_le_piece T ha σ t ξ lt)
  rw [Noise.map_map]; exact (Noise.map_congr (by simp)).le

theorem pi_le (t ξ) (lt : v + D.step a < v') :
    (Noise.pi D.Q.card fun _ => T.piece (D.line ha) (L.w + L.m + t) ξ v).map (.inr _ _) ≤ T.piece (D.sub ha) t ξ v' := by
  refine (Noise.map_iSup _).trans_le (Noise.iSup_le fun j h => ?_)
  obtain ⟨q, hq, rfl⟩ := D.index_onto j h
  refine le_trans ?_ (D.map_inK_piece_le_piece T ha hq t ξ lt)
  rw [Noise.map_map]; exact (Noise.map_congr (by simp [only])).le

theorem sub_le_total (t ξ) (lt : v < v') {x} (h : x ∈ T.piece (D.sub ha) t ξ v) : couple 0 x ∈ T.piece (D.total ha g w) t ξ v' := by
  simpa using T.map_piece_le' ((D.ext ha g).maps_inr w) ξ (t' := t) (by simp [Noise.map_le_iff]) lt (Noise.app_mem_map _ h)

theorem k_mem {t ξ r y k} (lt : v + 2 * D.step a < v') (h : couple r (couple y k) ∈ T.piece (D.total ha g w) t ξ v) :
    couple 0 k ∈ T.piece (D.sub ha) t ξ v' := by
  refine D.pi_le T ha t ξ (v := (v + v') / 2) (by linarith) (Noise.mem_map.2 ⟨k, D.mem_pi.2 fun q hq => ?_, by simp⟩)
  simpa using D.k_le T ha g w hq t ξ (v' := (v + v') / 2) (by linarith) (Noise.app_mem_map _ h)

theorem drop_total {t ξ r y k} (lt : v + 2 * D.step a < v') (h : couple r (couple y k) ∈ T.piece (D.total ha g w) t ξ v) :
    couple r (couple y 0) ∈ T.piece (D.total ha g w) t ξ v' := by
  obtain ⟨x, lt, lt'⟩ := exists_between lt
  simpa using sub_mem (T.piece_mono _ ξ le_rfl (u' := v') (by linarith [D.step_pos ha]) h)
    (D.sub_le_total T ha g w t ξ lt' (D.k_mem T ha g w lt h))

theorem drop_sub {t ξ y k} (lt : v + 2 * D.step a < v') (h : couple y k ∈ T.piece (D.sub ha) t ξ v) :
    couple y 0 ∈ T.piece (D.sub ha) t ξ v' := by
  obtain ⟨x, l, l'⟩ := exists_between (lt_sub_iff_add_lt.2 lt)
  simpa using sub_mem (T.piece_mono _ ξ le_rfl (u' := v') (by linarith [D.step_pos ha]) h)
    (D.k_mem T ha (.id _) 0 (lt_sub_iff_add_lt.1 l') (D.sub_le_total T ha _ _ t ξ l h))

theorem down_line : (D.line ha).down = a := by simp [Marking.down]

theorem sub_eq_box (t ξ) (lt : a + D.step a < v) : T.piece (D.sub ha) t ξ v = T.gen.box D.widths t := by
  obtain ⟨x, l, l'⟩ := exists_between (lt_sub_iff_add_lt.2 lt)
  have e (w) : T.piece (D.line ha) w ξ x = T.gen.β w := by simpa using T.piece_eq_box (D.line ha) w ξ (by rwa [down_line])
  refine le_antisymm (T.piece_le ..) ?_
  rw [box_eq, ← e, ← e]
  exact sup_le (D.conj_le T ha t ξ (by linarith [D.step_pos ha])) (D.pi_le T ha t ξ (by linarith))

end FiniteCoverTheory.DivisibilityMarkings.Poles
