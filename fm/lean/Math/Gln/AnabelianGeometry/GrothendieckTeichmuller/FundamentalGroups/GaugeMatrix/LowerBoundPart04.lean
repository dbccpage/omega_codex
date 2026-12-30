import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.LowerBoundPart03

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem eq_zero_of_zz_I_eq_zero {v : V} (h : zz Complex.I v = 0) : v = 0 := by
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp [zz] at a b
  ext k; fin_cases k <;> simp [a, b]

theorem complexCoord_smul (r : ℝ) (v : V) : zz Complex.I (r • v) = r * zz Complex.I v := by simp [zz]; ring
theorem complexCoord_add (v w : V) : zz Complex.I (v + w) = zz Complex.I v + zz Complex.I w := by simp [zz]; ring
theorem complexCoord_sub (v w : V) : zz Complex.I (v - w) = zz Complex.I v - zz Complex.I w := by simp [zz]; ring
theorem continuous_complexCoord₂ : Continuous (zz Complex.I) := by unfold zz; fun_prop

theorem not_pole_of_norm_lt_one {v : V} (h : ‖v‖ < 1) : ¬ Pole v := by
  intro H
  obtain ⟨m, hm⟩ := H 1
  have h1 := abs_lt.1 ((norm_le_pi_norm v 1).trans_lt h : |v 1| < 1)
  simp at hm
  have a : (m : ℝ) < 0 := by linarith
  have b : (-1 : ℝ) < m := by linarith
  have a' : m < 0 := by exact_mod_cast a
  have b' : -1 < m := by exact_mod_cast b
  omega

theorem exists_even_continuousOn_eq_add_zz_sq_mul {W : ℍ → V → ℂ} (hW : PillowcaseCoordinate W) : ∃ u : V → ℂ, ContinuousOn u (Metric.ball 0 1) ∧
    u 0 ≠ 0 ∧ (∀ h, W I h = W I 0 + zz Complex.I h ^ 2 * u h) ∧ ∀ h, ‖h‖ < 1 → u (-h) = u h := by
  obtain ⟨u, r, hr, hc, hu, hf⟩ := hW.loc2 0 (lat_zero_vector _) (not_pole_of_norm_lt_one (by simp))
  refine ⟨fun h => if h = 0 then u 0 else (W I h - W I 0) / zz Complex.I h ^ 2, fun h hh => ?_,
    by simpa using hu 0 (Metric.mem_ball_self hr), fun h => ?_, fun h hh => ?_⟩
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases h0 : h = 0
    · subst h0
      refine (hc.continuousAt (Metric.ball_mem_nhds _ hr)).congr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : V) hr] with k hk
      by_cases k0 : k = 0
      · simp [k0]
      · have := hf k hk k0
        have z : zz Complex.I k ≠ 0 := fun e => k0 (eq_zero_of_zz_I_eq_zero e)
        rw [zero_add] at this
        rw [if_neg k0, this]
        field_simp
        ring
    · have c1 : ContinuousOn (W I) (Metric.ball 0 1) :=
        hW.cont.comp (f := fun v : V => ((I : ℍ), v)) (by fun_prop) fun v hv => not_pole_of_norm_lt_one (mem_ball_zero_iff.1 hv)
      have c2 : ContinuousAt (fun h => (W I h - W I 0) / zz Complex.I h ^ 2) h :=
        ((c1.continuousAt (Metric.isOpen_ball.mem_nhds hh)).sub continuousAt_const).div
          (continuous_complexCoord₂.continuousAt.pow 2) (pow_ne_zero 2 fun e => h0 (eq_zero_of_zz_I_eq_zero e))
      refine c2.congr ?_
      filter_upwards [isOpen_ne.mem_nhds h0] with k hk
      rw [if_neg hk]
  · by_cases h0 : h = 0
    · simp [h0, zz]
    · have z : zz Complex.I h ≠ 0 := fun e => h0 (eq_zero_of_zz_I_eq_zero e)
      simp only [if_neg h0]
      field_simp
      ring
  · have a : W I (-h) = W I h := (hW.eq_iff I _ _ (not_pole_of_norm_lt_one (by simpa using hh)) (not_pole_of_norm_lt_one hh)).2
      (.inr (by simpa using lat_zero_vector 2))
    have b : zz Complex.I (-h) ^ 2 = zz Complex.I h ^ 2 := by simp [zz]; ring
    simp only [neg_eq_zero, a, b]

abbrev AuxiliaryTupleSpace (K : Type) : Type := {w : K → V // dgeLin w ∧ ∀ i, ‖w i‖ < 1}

def auxiliaryTupleMap (K : Type) : C(AuxiliaryTupleSpace K, X K) :=
  ⟨fun w => ⟨(I, w.1), ok_of_lin_of_norm_lt_one w.2.1 w.2.2⟩, by fun_prop⟩

def optionLabelEmbedding (K : Type) : Option K ↪ Fin 3 ⊕ K :=
  ⟨fun o => o.elim (.inl 0) .inr, by rintro (_ | i) (_ | j) h <;> simp_all⟩

theorem ep_zero_eq_zero : ep 0 = 0 := by ext k; fin_cases k <;> rfl

theorem conf_mk_eq_mk_of_affine {J : Type} {a b : PlaneConfiguration J} (c d : ℂ) (hc : c ≠ 0) (h : ∀ i, b.1 i = c * a.1 i + d) :
    mk a = mk b := Quotient.sound ⟨c, d, hc, h⟩

theorem sub_or_add_eq_zero_of_zz_sq_eq {v w : V} (h : zz Complex.I v ^ 2 = zz Complex.I w ^ 2) : v - w = 0 ∨ v + w = 0 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact .inl (eq_zero_of_zz_I_eq_zero (by rw [complexCoord_sub, h, sub_self]))
  · exact .inr (eq_zero_of_zz_I_eq_zero (by rw [complexCoord_add, h, neg_add_cancel]))

variable (e : El) {K : Type} [Finite K]

theorem exists_sign_invariant_homotopy_gaugeLowerBound : ∃ (C : C(unitInterval × AuxiliaryTupleSpace K, PlaneConfiguration (Option K))) (c : ℂ), c ≠ 0 ∧
    (∀ w o, (C (0, w)).1 o = c * o.elim 0 fun i => zz Complex.I (w.1 i) ^ 2) ∧
    (∀ w, mk (C (1, w)) = fg (optionLabelEmbedding K) (e.Wm K (auxiliaryTupleMap K w))) ∧
    ∀ (w w' : AuxiliaryTupleSpace K) r, (∀ i, w'.1 i = w.1 i ∨ w'.1 i = - w.1 i) → C (r, w') = C (r, w) := by
  obtain ⟨u, hc, h0, hf, hev⟩ := exists_even_continuousOn_eq_add_zz_sq_mul e.pillowcaseCoordinate₂
  have nb : ∀ (z : unitInterval × AuxiliaryTupleSpace K) i, ‖(z.1 : ℝ) • z.2.1 i‖ < 1 := fun z i => by
    rw [norm_smul, Real.norm_of_nonneg z.1.2.1]
    nlinarith [norm_nonneg (z.2.1 i), z.1.2.1, z.1.2.2, z.2.2.2 i]
  let F : unitInterval × AuxiliaryTupleSpace K → Option K → ℂ := fun z o =>
    o.elim 0 fun i => zz Complex.I (z.2.1 i) ^ 2 * u ((z.1 : ℝ) • z.2.1 i)
  have key : ∀ (z : unitInterval × AuxiliaryTupleSpace K) (y : X K) (a : PlaneConfiguration (Fin 3 ⊕ K)), y.1 = (I, (z.1 : ℝ) • z.2.1) →
      a.1 = Sum.elim (fun k => e.W y.1.1 (ep k)) (fun i => e.W y.1.1 (y.1.2 i)) →
      ∀ o, (forgetConfiguration (optionLabelEmbedding K) a).1 o = ((z.1 : ℝ) : ℂ) ^ 2 * F z o + e.W I 0 := by
    intro z y a hy ha o
    change a.1 (optionLabelEmbedding K o) = _
    rw [ha, hy]
    cases o with
    | none => change e.W I (ep 0) = _ * 0 + _; rw [ep_zero_eq_zero]; ring
    | some i =>
      change e.W I ((z.1 : ℝ) • z.2.1 i) = _ * (_ * _) + _
      rw [hf, complexCoord_smul]; ring
  have inj : ∀ z, Function.Injective (F z) := by
    intro z
    by_cases hz : (z.1 : ℝ) = 0
    · have n0 : ∀ i, F z (some i) ≠ 0 := fun i => by
        simp only [F, hz, zero_smul, Option.elim]
        exact mul_ne_zero (pow_ne_zero 2 fun e => z.2.2.1.1 i (eq_zero_of_zz_I_eq_zero e)) h0
      rintro (_ | i) (_ | j) h
      · rfl
      · exact (n0 j h.symm).elim
      · exact (n0 i h).elim
      · by_contra ij
        simp only [F, hz, zero_smul, Option.elim] at h
        have := z.2.2.1.2 i j fun e => ij (congrArg some e)
        exact (sub_or_add_eq_zero_of_zz_sq_eq (mul_right_cancel₀ h0 h)).elim this.1 this.2
    · let y : X K := ⟨(I, (z.1 : ℝ) • z.2.1), ok_of_lin_of_norm_lt_one (lin_smul_of_ne_zero z.2.2.1 hz) (nb z)⟩
      obtain ⟨a, ha, -⟩ := e.cov.rep K y
      intro o o' h
      apply (forgetConfiguration (optionLabelEmbedding K) a).2
      rw [key z y a rfl ha, key z y a rfl ha, h]
  have cont : Continuous F := continuous_pi fun o => by
    cases o with
    | none => exact continuous_const
    | some i =>
      have c0 : Continuous fun z : unitInterval × AuxiliaryTupleSpace K => z.2.1 i :=
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_complexCoord₂.comp c0).pow 2).mul
        (hc.comp_continuous (f := fun z : unitInterval × AuxiliaryTupleSpace K => (z.1 : ℝ) • z.2.1 i)
          ((continuous_subtype_val.comp continuous_fst).smul c0)
          fun z => mem_ball_zero_iff.2 (nb z i))
  refine ⟨⟨fun z => ⟨F z, inj z⟩, cont.subtype_mk _⟩, u 0, h0, fun w o => ?_, fun w => ?_, fun w w' r h => ?_⟩
  · cases o <;> simp [F, mul_comm]
  · obtain ⟨a, ha, h⟩ := e.cov.rep K (auxiliaryTupleMap K w)
    rw [h, fg_mk]
    exact conf_mk_eq_mk_of_affine _ _ (by simp) (key (1, w) _ a (by simp [auxiliaryTupleMap]) ha)
  · refine Subtype.ext (funext fun o => ?_)
    cases o with
    | none => rfl
    | some i =>
      change zz _ (w'.1 i) ^ 2 * u ((r : ℝ) • w'.1 i) = zz _ (w.1 i) ^ 2 * u ((r : ℝ) • w.1 i)
      rcases h i with h | h <;> rw [h]
      rw [smul_neg, hev _ (nb (r, w) i)]
      congr 1
      simp [zz]; ring

theorem exists_continuous_zz_sq_lift (β : C(unitInterval, ℂ)) (hβ : ∀ t, β t ≠ 0) (v : V) (h : β 0 = zz Complex.I v ^ 2) :
    ∃ η : C(unitInterval, V), η 0 = v ∧ ∀ t, zz Complex.I (η t) ^ 2 = β t := by
  have hv : zz Complex.I v ≠ 0 := fun e => hβ 0 (by rw [h, e]; simp)
  obtain ⟨Γ, hΓ, h0⟩ := (isCoveringMap_npow (𝕜 := ℂ) 2 (by simp)).exists_path_lifts
    ⟨fun t => ⟨β t, hβ t⟩, by fun_prop⟩ ⟨_, hv⟩ (Subtype.ext h)
  refine ⟨⟨fun t => ![(Γ t).1.im, (Γ t).1.re], by fun_prop⟩, ?_, fun t => ?_⟩
  · ext k; fin_cases k <;> simp [h0, zz]
  · refine Eq.trans ?_ (congrArg Subtype.val (congrFun hΓ t))
    change _ = (Γ t).1 ^ 2
    congr 1
    apply Complex.ext <;> simp [zz]

end PadicSections.GrothendieckTeichmullerTheory.R
