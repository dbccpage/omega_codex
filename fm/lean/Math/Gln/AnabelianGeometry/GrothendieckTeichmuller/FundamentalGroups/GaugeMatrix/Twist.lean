import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Hypotheses
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem isClusterTwist_of_homotopic_turn (hh : T.HomotopyStatement) {J : Type} (A : Set J) (H : C(unitInterval × unitInterval, PlaneConfiguration J))
    (hc : ∀ t, H (t, 1) = H (t, 0)) (z : ℂ) (r : ℝ)
    (h1 : ∀ i ∈ A, ‖(H (0, 0)).1 i - z‖ < r) (h2 : ∀ i ∉ A, r < ‖(H (0, 0)).1 i - z‖)
    (h3 : ∀ s : unitInterval, (∀ i ∈ A, (H (0, s)).1 i =
      z + Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * ((H (0, 0)).1 i - z)) ∧
      ∀ i ∉ A, (H (0, s)).1 i = (H (0, 0)).1 i)
    {a b : M J} (δ : Path a b) (hδ : ∀ s, δ s = mk (H (1, s))) : IsClusterTwist A a (cls δ) := by
  let f : C(unitInterval, PlaneConfiguration J) := ⟨fun s => H (0, s), by fun_prop⟩
  let g : C(unitInterval, PlaneConfiguration J) := ⟨fun s => H (1, s), by fun_prop⟩
  let F : f.Homotopy g := ⟨H, fun _ => rfl, fun _ => rfl⟩
  let p : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have h := (hh _ _ f g F 0 1).2 _ (cls_mem p)
  let γ : Path (H (0, 0)) (H (0, 0)) := ⟨f, rfl, hc 0⟩
  have ha : a = mk (H (1, 0)) := by rw [← hδ, δ.source]
  have e1 : cls (F.evalAt 1) = cls (F.evalAt 0) := cls_congr _ _ fun t => hc t
  have e2 : profinitePathMap f (cls p) = cls γ := by rw [gmap_cls_eq_cls_map]; exact cls_congr _ _ fun _ => rfl
  have e3 : profinitePathMap mk (profinitePathMap g (cls p)) = cls δ := by
    rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]; exact cls_congr _ _ fun s => (hδ s).symm
  refine ⟨_, γ, ⟨z, r, h1, h2, h3⟩, profinitePathMap mk (cls (F.evalAt 0)), ?_, ?_⟩
  · rw [ha]; exact P.map mk (cls_mem _)
  · rw [e1, e2] at h
    rw [← e3, eq_mul_inv_iff_mul_eq, ← map_mul, h, map_mul]

theorem ne_odd_of_abs_lt_one {a : ℝ} (h : |a| < 1) (m : ℤ) : a ≠ 2 * m + 1 := by
  rintro rfl
  have : |2 * m + 1| < (1 : ℤ) := by exact_mod_cast h
  rw [abs_lt] at this; omega

theorem abs_apply_lt_one_of_norm_lt_one {v : V} (h : ‖v‖ < 1) (k) : |v k| < 1 := (norm_le_pi_norm v k).trans_lt h

theorem not_pole_of_mem_unit_ball {v : V} (h : ‖v‖ < 1) : ¬ Pole v := fun p => by
  obtain ⟨m, hm⟩ := p 1
  apply ne_odd_of_abs_lt_one (abs_apply_lt_one_of_norm_lt_one h 1) m
  simp at hm; linarith

theorem twoTorsionPoint_not_pole (k) : ¬ Pole (ep k) := fun p => by
  fin_cases k
  · obtain ⟨m, hm⟩ := p 1
    apply ne_odd_of_abs_lt_one (a := 0) (by simp) m
    simp [ep] at hm; linarith
  all_goals
    obtain ⟨m, hm⟩ := p 0
    apply ne_odd_of_abs_lt_one (a := 0) (by simp) (-m)
    simp [ep] at hm; push_cast; linarith

theorem eq_zero_of_lattice_two_of_norm_lt {v : V} (h : ‖v‖ < 2) (l : Lat 2 v) : v = 0 := by
  funext k
  obtain ⟨m, hm⟩ := l k
  have h1 : |v k| < 2 := (norm_le_pi_norm v k).trans_lt h
  rw [hm] at h1
  have : |2 * m| < (2 : ℤ) := by exact_mod_cast h1
  rw [abs_lt] at this
  have : m = 0 := by omega
  simp [hm, this]

theorem lattice_zero_vector (n : ℤ) : Lat n 0 := fun _ => ⟨0, by simp⟩

variable {W : ℍ → V → ℂ}

theorem periodCoord_sq_eq_of_pillowcase_eq (p : PillowcaseCoordinate W) {v w : V} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (h : W I v = W I w) :
    zz Complex.I v ^ 2 = zz Complex.I w ^ 2 := by
  rcases (p.eq_iff _ _ _ (not_pole_of_mem_unit_ball hv) (not_pole_of_mem_unit_ball hw)).1 h with h | h
  · rw [sub_eq_zero.1 (eq_zero_of_lattice_two_of_norm_lt (by linarith [norm_sub_le v w]) h)]
  · rw [eq_neg_of_add_eq_zero_left (eq_zero_of_lattice_two_of_norm_lt (by linarith [norm_add_le v w]) h)]
    simp [zz]; ring

theorem pillowcase_ne_halfPeriod_value (p : PillowcaseCoordinate W) {v : V} (hv : ‖v‖ < 1) (k : Fin 3) (hk : k ≠ 0) : W I v ≠ W I (ep k) := fun h => by
  have e : ep k 0 = 1 := by fin_cases k <;> simp [ep] at hk ⊢
  rcases (p.eq_iff _ _ _ (not_pole_of_mem_unit_ball hv) (twoTorsionPoint_not_pole k)).1 h with h | h
  · obtain ⟨m, hm⟩ := h 0
    apply ne_odd_of_abs_lt_one (abs_apply_lt_one_of_norm_lt_one hv 0) m
    simp [e] at hm; linarith
  · obtain ⟨m, hm⟩ := h 0
    apply ne_odd_of_abs_lt_one (abs_apply_lt_one_of_norm_lt_one hv 0) (m - 1)
    simp [e] at hm; push_cast; linarith

theorem eq_zero_of_periodCoord_I_eq_zero {v : V} (h : zz Complex.I v = 0) : v = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [zz] at h1 h2
  funext k; fin_cases k <;> simp [h1, h2]

theorem norm_le_norm_zz_I (v : V) : ‖v‖ ≤ ‖zz Complex.I v‖ := by
  have h1 := Complex.abs_re_le_norm (zz Complex.I v)
  have h2 := Complex.abs_im_le_norm (zz Complex.I v)
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro k; fin_cases k
  · simpa [zz] using h2
  · simpa [zz] using h1

theorem zz_rot_eq_exp_mul (θ : ℝ) (v : V) : zz Complex.I (rot θ v) = Complex.exp (θ * Complex.I) * zz Complex.I v := by
  rw [Complex.exp_mul_I]
  simp only [zz, rot, cons_val_zero, cons_val_one]
  push_cast
  linear_combination (-(Complex.sin θ * v 0)) * Complex.I_mul_I

theorem zz_I_smul (t : ℝ) (v : V) : zz Complex.I (t • v) = t * zz Complex.I v := by
  simp [zz]; ring

theorem exists_even_unit_quadratic_expansion (p : PillowcaseCoordinate W) : ∃ U : V → ℂ, ContinuousOn U (Metric.ball 0 1) ∧ ∀ h, ‖h‖ < 1 →
    U h ≠ 0 ∧ U (-h) = U h ∧ W I h = W I 0 + zz Complex.I h ^ 2 * U h := by
  have h0 : ‖(0 : V)‖ < 1 := by simp
  obtain ⟨u, r, hr, uc, un, ue⟩ := p.loc2 0 (lattice_zero_vector 1) (not_pole_of_mem_unit_ball h0)
  refine ⟨fun h => if h = 0 then u 0 else (W I h - W I 0) / zz Complex.I h ^ 2, fun h hh => ?_,
    fun h hh => ?_⟩
  · apply ContinuousAt.continuousWithinAt
    by_cases e : h = 0
    · subst e
      have hb := Metric.ball_mem_nhds (0 : V) hr
      refine (uc.continuousAt hb).congr ?_
      filter_upwards [hb] with k hk
      split_ifs with e
      · rw [e]
      · have := ue k hk e
        have hz : zz Complex.I k ≠ 0 := fun z => e (eq_zero_of_periodCoord_I_eq_zero z)
        rw [zero_add, zpow_ofNat] at this
        rw [this]; field_simp; ring
    · have c1 : ContinuousOn (W I) (Metric.ball 0 1) :=
        p.cont.comp (f := fun v : V => (I, v)) (by fun_prop) fun v hv => not_pole_of_mem_unit_ball (by simpa using hv)
      have c2 : Continuous (zz Complex.I) := by unfold zz; fun_prop
      refine (((c1.continuousAt (Metric.isOpen_ball.mem_nhds hh)).sub continuousAt_const (g := fun _ => W I 0)).div
        (c2.pow 2).continuousAt (pow_ne_zero _ fun z => e (eq_zero_of_periodCoord_I_eq_zero z))).congr ?_
      filter_upwards [isOpen_ne.mem_nhds e] with k hk
      simp [hk]
  · by_cases e : h = 0
    · subst e
      simpa [zz] using un 0 (Metric.mem_ball_self hr)
    · have hz : zz Complex.I h ≠ 0 := fun z => e (eq_zero_of_periodCoord_I_eq_zero z)
      have hn : W I (-h) = W I h := (p.eq_iff _ _ _ (not_pole_of_mem_unit_ball (by simpa using hh)) (not_pole_of_mem_unit_ball hh)).2
        (.inr (by simpa using lattice_zero_vector 2))
      have hz2 : zz Complex.I (-h) ^ 2 = zz Complex.I h ^ 2 := by simp [zz]; ring
      simp only [e, neg_eq_zero, if_false, hn, hz2, true_and]
      refine ⟨div_ne_zero (sub_ne_zero.2 fun q => ?_) (pow_ne_zero _ hz), by field_simp; ring⟩
      have := periodCoord_sq_eq_of_pillowcase_eq p hh h0 q
      exact pow_ne_zero 2 hz (by rw [this]; simp [zz])


theorem isClusterTwist_compl_of_family (hh : T.HomotopyStatement) {K : Type} [Finite K] (E : Fin 3 → ℂ) (hE : Function.Injective E)
    (Q : K → unitInterval × unitInterval → ℂ) (qc : ∀ i, Continuous (Q i)) (q0 : ∀ i w, Q i w ≠ 0)
    (qi : ∀ i j w, Q i w = Q j w → i = j) (q1 : ∀ i t, Q i (t, 1) = Q i (t, 0))
    (qe : ∀ i s, Q i (0, s) = Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * Q i (0, 0))
    (qn : ∀ i w k, k ≠ 0 → E 0 + ((w.1 : ℝ) ^ 2 : ℝ) * Q i w ≠ E k)
    {a b : MM K} (δ : Path a b)
    (hδ : ∀ s, ∃ c : PlaneConfiguration (Fin 3 ⊕ K), c.1 = (Sum.elim E fun i => E 0 + Q i (1, s)) ∧ δ s = mk c) :
    IsClusterTwist ({.inl 1, .inl 2}ᶜ) a (cls δ) := by
  have := Fintype.ofFinite K
  obtain ⟨B, hB⟩ := (isCompact_range (continuous_pi qc : Continuous fun w i => Q i w)).isBounded.exists_pos_norm_le
  have hb : ∀ i w, ‖Q i w‖ ≤ B := fun i w => (norm_le_pi_norm (fun i => Q i w) i).trans (hB.2 _ ⟨w, rfl⟩)
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, ∀ k, k ≠ 0 → r < ‖E k - E 0‖ := by
    have a1 : 0 < ‖E 1 - E 0‖ := norm_pos_iff.2 (sub_ne_zero.2 (hE.ne (by decide)))
    have a2 : 0 < ‖E 2 - E 0‖ := norm_pos_iff.2 (sub_ne_zero.2 (hE.ne (by decide)))
    obtain ⟨r, r0, h⟩ := exists_between (lt_min a1 a2)
    refine ⟨r, r0, fun k hk => ?_⟩
    fin_cases k
    · exact (hk rfl).elim
    · exact h.trans_le (min_le_left _ _)
    · exact h.trans_le (min_le_right _ _)
  obtain ⟨d, d0, hd⟩ := exists_between (lt_min (div_pos r0 hB.1) one_pos)
  have d1 : d < 1 := hd.trans_le (min_le_right _ _)
  have d2 : d * B < r := (lt_div_iff₀ hB.1).1 (hd.trans_le (min_le_left _ _))
  have sm : ∀ i w, ‖(d : ℂ) * Q i w‖ < r := fun i w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg d0.le]
    exact (mul_le_mul_of_nonneg_left (hb i w) d0.le).trans_lt d2
  let φ : unitInterval → ℂ := fun t => (max ((t : ℝ) ^ 2) d : ℝ)
  have φc : Continuous φ := by fun_prop
  have φn : ∀ t, φ t ≠ 0 := fun t => Complex.ofReal_ne_zero.2 (d0.trans_le (le_max_right _ _)).ne'
  have φ0 : φ 0 = d := by simp [φ, d0.le]
  have φ1 : φ 1 = 1 := by simp [φ, d1.le]
  have ne : ∀ i w k, E 0 + φ w.1 * Q i w ≠ E k := fun i w k h => by
    by_cases hk : k = 0
    · subst hk
      exact mul_ne_zero (φn _) (q0 i w) (by linear_combination h)
    · rcases max_choice ((w.1 : ℝ) ^ 2) d with e | e
      · simp only [φ, e] at h; exact qn i w k hk h
      · simp only [φ, e] at h
        have := hr k hk
        rw [← h, add_sub_cancel_left] at this
        exact this.asymm (sm i w)
  let H : C(unitInterval × unitInterval, PlaneConfiguration (Fin 3 ⊕ K)) :=
    ⟨fun w => ⟨Sum.elim E fun i => E 0 + φ w.1 * Q i w, hE.sumElim
      (fun i j h => qi i j w (mul_left_cancel₀ (φn _) (add_left_cancel h))) fun k i h => ne i w k h.symm⟩,
      Continuous.subtype_mk (continuous_pi fun o => by
        cases o with
        | inl k => exact continuous_const
        | inr i => exact continuous_const.add ((φc.comp continuous_fst).mul (qc i))) _⟩
  have m1 : ∀ k : Fin 3, (Sum.inl k : Fin 3 ⊕ K) ∈ ({.inl 1, .inl 2}ᶜ : Set (Fin 3 ⊕ K)) ↔ k = 0 := by
    intro k; fin_cases k <;> simp
  refine isClusterTwist_of_homotopic_turn hh _ H (fun t => Subtype.ext ?_) (E 0) r ?_ ?_ (fun s => ⟨?_, ?_⟩) δ fun s => ?_
  · simp [H, q1]
  · rintro (k | i) h
    · simp [H, (m1 k).1 h, r0]
    · show ‖E 0 + φ 0 * Q i _ - E 0‖ < r
      rw [add_sub_cancel_left, φ0]; exact sm _ _
  · rintro (k | i) h
    · exact hr k (mt (m1 k).2 h)
    · simp at h
  · rintro (k | i) h
    · simp [H, (m1 k).1 h]
    · show E 0 + φ 0 * Q i _ = E 0 + _ * (E 0 + φ 0 * Q i _ - E 0)
      rw [qe i s]; ring
  · rintro (k | i) h
    · rfl
    · simp at h
  · obtain ⟨c, h1, h2⟩ := hδ s
    rw [h2]; congr 1; apply Subtype.ext
    simp [H, h1, φ1]

theorem lattice_two_of_periodCoord_sq_eq {v w : V} (h : zz Complex.I v ^ 2 = zz Complex.I w ^ 2) : Lat 2 (v - w) ∨ Lat 2 (v + w) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · left; rw [eq_zero_of_periodCoord_I_eq_zero (v := v - w) (by simp [zz] at h ⊢; linear_combination h)]; exact lattice_zero_vector 2
  · right; rw [eq_zero_of_periodCoord_I_eq_zero (v := v + w) (by simp [zz] at h ⊢; linear_combination h)]; exact lattice_zero_vector 2

theorem halfTurn_isTwist_of_homotopy (hh : T.HomotopyStatement) : D4 := by
  rintro e K _ x T hI hn ⟨γ, hγ, rfl⟩
  obtain ⟨U, uc, hU⟩ := exists_even_unit_quadratic_expansion e.pillowcaseCoordinate₂
  simp only [Nat.cast_one, one_mul] at hγ
  have e0 : ep 0 = 0 := by funext k; fin_cases k <;> simp [ep]
  have r0 : ∀ v, rot 0 v = v := fun v => by funext k; fin_cases k <;> simp [rot]
  have r1 : ∀ v, rot Real.pi v = -v := fun v => by funext k; fin_cases k <;> simp [rot]
  have g0 : γ 0 = x := Subtype.ext (Prod.ext (by rw [(hγ 0).1, hI]) (funext fun i => by
    rw [(hγ 0).2]; simp [r0]))
  let v : K → unitInterval → V := fun i s => (γ s).1.2 i
  have vc : ∀ i, Continuous (v i) := fun i => by fun_prop
  have vz : ∀ i s, zz Complex.I (v i s) = Complex.exp ((Real.pi * s : ℝ) * Complex.I) * zz Complex.I (x.1.2 i) :=
    fun i s => by simp only [v]; rw [(hγ s).2, zz_rot_eq_exp_mul]
  have vn : ∀ i (w : unitInterval × unitInterval), ‖(w.1 : ℝ) • v i w.2‖ < 1 := fun i w => by
    have := norm_le_norm_zz_I (v i w.2)
    rw [vz, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at this
    rw [norm_smul, Real.norm_of_nonneg w.1.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) w.1.2.2).trans_lt (this.trans_lt (hn i))
  have v1 : ∀ i, v i 1 = -v i 0 := fun i => by simp [v, (hγ _).2, r0, r1]
  have c2 : Continuous (zz Complex.I) := by unfold zz; fun_prop
  have key : ∀ i (w : unitInterval × unitInterval), e.W I ((w.1 : ℝ) • v i w.2) = e.W I 0 +
      ((w.1 : ℝ) ^ 2 : ℝ) * (zz Complex.I (v i w.2) ^ 2 * U ((w.1 : ℝ) • v i w.2)) := fun i w => by
    rw [(hU _ (vn i w)).2.2, zz_I_smul]; push_cast; ring
  rw [El.w, curveClass₂, gmap_cls_eq_cls_map, ← g0]
  refine isClusterTwist_compl_of_family hh (fun k => e.W I (ep k)) ?_
    (fun i w => zz Complex.I (v i w.2) ^ 2 * U ((w.1 : ℝ) • v i w.2)) (fun i => ?_) (fun i w => ?_)
    (fun i j w h => ?_) (fun i t => ?_) (fun i s => ?_) (fun i w k hk => ?_) _ fun s => ?_
  · obtain ⟨a, ha, -⟩ := e.cov.rep K x
    intro k l h
    refine Sum.inl_injective (a.2 (a₁ := .inl k) (a₂ := .inl l) ?_)
    rw [ha]; simpa [hI] using h
  · have := vc i
    exact ((c2.comp (this.comp continuous_snd)).pow 2).mul
      (uc.comp_continuous (by fun_prop) fun w => mem_ball_zero_iff.2 (vn i w))
  · refine mul_ne_zero (pow_ne_zero _ fun h => (γ w.2).2.1 i ?_) (hU _ (vn i w)).1
    rw [show (γ w.2).1.2 i = 0 from eq_zero_of_periodCoord_I_eq_zero h]; exact lattice_zero_vector 1
  · by_contra ij
    have o := (γ w.2).2.2 i j ij
    refine (lattice_two_of_periodCoord_sq_eq (v := v i w.2) (w := v j w.2) ?_).elim o.1 o.2
    by_cases t : (w.1 : ℝ) = 0
    · simp only [t, zero_smul] at h
      exact mul_right_cancel₀ (hU 0 (by simp)).1 h
    · have := periodCoord_sq_eq_of_pillowcase_eq e.pillowcaseCoordinate₂ (vn i w) (vn j w) (by rw [key, key, h])
      rw [zz_I_smul, zz_I_smul, mul_pow, mul_pow] at this
      exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 t)) this
  · simp only [v1, smul_neg]
    rw [(hU _ (vn i (t, 0))).2.1]
    congr 1; simp [zz]; ring
  · simp only [vz, Set.Icc.coe_zero, zero_smul, mul_pow, ← Complex.exp_nat_mul]
    simp only [← mul_assoc, ← Complex.exp_add]
    congr 3; push_cast; ring
  · simp only [e0]
    rw [← key]; exact pillowcase_ne_halfPeriod_value e.pillowcaseCoordinate₂ (vn i w) k hk
  · obtain ⟨a, ha, h⟩ := e.cov.rep K (γ s)
    refine ⟨a, ?_, h⟩
    rw [ha]
    simp only [(hγ s).1, e0]
    congr 1; funext i
    simpa using key i (1, s)

theorem halfTurn_isTwist (l : BaseFacts) (_ : D2) : D4 := halfTurn_isTwist_of_homotopy l.ta.homotopy_holds

theorem isClusterTwist_halfTurn (hy : Hy) (e : El) (K : Type) [Finite K] (x : X K) (hI : x.1.1 = I)
    (hn : ∀ i, ‖x.1.2 i‖ ≤ 1 / 2) (T : G (MM K)) (hT : e.IsHalfTurnLoop 1 x T) :
    IsClusterTwist ({.inl 1, .inl 2}ᶜ) (e.Wm K x) T := by
  refine halfTurn_isTwist_of_homotopy hy.ta.homotopy_holds e K x T hI (fun i => ?_) hT
  have a := abs_le.1 ((norm_le_pi_norm (x.1.2 i) 0).trans (hn i))
  have b := abs_le.1 ((norm_le_pi_norm (x.1.2 i) 1).trans (hn i))
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp [zz]
  nlinarith [a.1, a.2, b.1, b.2]

end PadicSections.GrothendieckTeichmullerTheory.R
