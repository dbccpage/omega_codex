import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.AvoidedCircles

namespace AbsoluteGrothendieck.PuncturedLineGroup.In
open Polynomial Filter Topology Asymptotics

variable {L : Type} [Field L] [Algebra ℂ L] {R : Subalgebra ℂ L} {x : R}

structure IsHalfPlaneFunction (l : ℂ → ℝ) : Prop where
  con : ∀ T : ℝ, IsPreconnected {u : ℂ | T < l u}
  le : ∀ u : ℂ, l u ≤ ‖u‖

theorem exists_norm_ratio_eventually_lt_or_gt (hA : AvoidsLargeCircles R x) {l : ℂ → ℝ} (hl : IsHalfPlaneFunction l) {T0 : ℝ} {s : ℂ → (R →ₐ[ℂ] ℂ)}
    (hs : CurveFundamentalGroupGenerators.Sec x {u : ℂ | T0 < l u} s) (a b : R) (hb : b ≠ 0) (M : ℝ) :
    ∃ r : ℝ, M < r ∧ ((∀ᶠ u in comap l atTop, ‖s u a‖ < r * ‖s u b‖) ∨
      ∀ᶠ u in comap l atTop, r * ‖s u b‖ < ‖s u a‖) := by
  obtain ⟨r, T, h1, h2⟩ := hA a b hb M
  refine ⟨r, h1, ?_⟩
  have hsub : {u : ℂ | max T T0 < l u} ⊆ {u : ℂ | T0 < l u} := fun u hu =>
    show T0 < l u from (le_max_right T T0).trans_lt hu
  have hc : ContinuousOn (fun u : ℂ => ‖s u a‖ - r * ‖s u b‖) {u : ℂ | max T T0 < l u} :=
    ((hs.2 a).continuousOn.norm.sub (continuousOn_const.mul (hs.2 b).continuousOn.norm)).mono hsub
  have hne : ∀ u ∈ {u : ℂ | max T T0 < l u}, ‖s u a‖ - r * ‖s u b‖ ≠ 0 := fun u hu =>
    sub_ne_zero.2 (h2 (s u) (by
      rw [hs.1 u (hsub hu)]
      exact ((le_max_left T T0).trans_lt hu).trans_le (hl.le u)))
  have hev : ∀ᶠ u in comap l atTop, u ∈ {u : ℂ | max T T0 < l u} :=
    tendsto_comap.eventually (eventually_gt_atTop _)
  by_cases h : ∀ u ∈ {u : ℂ | max T T0 < l u}, ‖s u a‖ < r * ‖s u b‖
  · exact Or.inl (hev.mono h)
  push Not at h
  obtain ⟨v, hv, hv'⟩ := h
  refine Or.inr (hev.mono fun u hu => ?_)
  by_contra hn
  obtain ⟨w, hw, hw'⟩ := (hl.con _).intermediate_value hu hv hc
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨sub_nonpos.2 (not_lt.1 hn), sub_nonneg.2 hv'⟩)
  exact hne w hw hw'

def Bd (F : Filter ℂ) (s : ℂ → (R →ₐ[ℂ] ℂ)) : Subring L where
  carrier := {z | ∃ a b : R, b ≠ 0 ∧ z * b = a ∧ (fun u : ℂ => s u a) =O[F] fun u : ℂ => s u b}
  mul_mem' := by
    rintro z w ⟨a, b, hb, h, o⟩ ⟨a', b', hb', h', o'⟩
    refine ⟨a * a', b * b', mul_ne_zero hb hb', ?_, by simpa only [map_mul] using o.mul o'⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, ← h, ← h']; ring
  one_mem' := ⟨1, 1, one_ne_zero, by simp, isBigO_refl _ _⟩
  add_mem' := by
    rintro z w ⟨a, b, hb, h, o⟩ ⟨a', b', hb', h', o'⟩
    refine ⟨a * b' + b * a', b * b', mul_ne_zero hb hb', ?_, ?_⟩
    · rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, ← h, ← h']; ring
    · simpa only [map_mul, map_add] using
        (o.mul (isBigO_refl (fun u : ℂ => s u b') F)).add ((isBigO_refl (fun u : ℂ => s u b) F).mul o')
  zero_mem' := ⟨0, 1, one_ne_zero, by simp, by simpa only [map_zero] using isBigO_zero _ _⟩
  neg_mem' := by
    rintro z ⟨a, b, hb, h, o⟩
    exact ⟨-a, b, hb, by rw [Subalgebra.coe_neg, ← h]; ring, by simpa only [map_neg] using o.neg_left⟩

theorem in_val (hA : AvoidsLargeCircles R x) (hf : ∀ z : L, ∃ a b : R, b ≠ 0 ∧ z * b = a) {l : ℂ → ℝ} (hl : IsHalfPlaneFunction l) {T0 : ℝ}
    {s : ℂ → (R →ₐ[ℂ] ℂ)} (hs : CurveFundamentalGroupGenerators.Sec x {u : ℂ | T0 < l u} s) (z : L) :
    z ∈ Bd (comap l atTop) s ∨ z⁻¹ ∈ Bd (comap l atTop) s := by
  by_cases hz : z = 0
  · left; rw [hz]; exact zero_mem _
  obtain ⟨a, b, hb, hab⟩ := hf z
  obtain ⟨r, hr, h | h⟩ := exists_norm_ratio_eventually_lt_or_gt hA hl hs a b hb 0
  · exact Or.inl ⟨a, b, hb, hab, IsBigO.of_bound r (h.mono fun u hu => hu.le)⟩
  · refine Or.inr ⟨b, a, fun h0 => ?_, ?_, IsBigO.of_bound r⁻¹ (h.mono fun u hu => ?_)⟩
    · rw [h0] at hab
      exact mul_ne_zero hz (fun h1 => hb (Subtype.ext h1)) hab
    · rw [← hab, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    · rw [le_inv_mul_iff₀ hr]; exact hu.le

theorem in_tr (hA : AvoidsLargeCircles R x) {l l' : ℂ → ℝ} (hl : IsHalfPlaneFunction l') {T0 : ℝ} {s s' : ℂ → (R →ₐ[ℂ] ℂ)}
    (hs : CurveFundamentalGroupGenerators.Sec x {u : ℂ | T0 < l' u} s') (hne : (comap l atTop ⊓ comap l' atTop).NeBot)
    (he : ∀ᶠ u in comap l atTop ⊓ comap l' atTop, s u = s' u) {z : L} (hz : z ∈ Bd (comap l atTop) s) :
    z ∈ Bd (comap l' atTop) s' := by
  obtain ⟨a, b, hb, hab, o⟩ := hz
  obtain ⟨M, hM⟩ := o.bound
  obtain ⟨r, hr, h | h⟩ := exists_norm_ratio_eventually_lt_or_gt hA hl hs a b hb M
  · exact ⟨a, b, hb, hab, IsBigO.of_bound r (h.mono fun u hu => hu.le)⟩
  · obtain ⟨u, h1, h2, h3⟩ := ((hM.filter_mono inf_le_left).and ((h.filter_mono inf_le_right).and he)).exists
    rw [h3] at h1
    exact absurd (h1.trans (mul_le_mul_of_nonneg_right hr.le (norm_nonneg _))) (not_le.2 h2)

theorem coordinate_notMem_bounded (hA : AvoidsLargeCircles R x) {l : ℂ → ℝ} (hl : IsHalfPlaneFunction l) {T0 : ℝ} {s : ℂ → (R →ₐ[ℂ] ℂ)}
    (hs : CurveFundamentalGroupGenerators.Sec x {u : ℂ | T0 < l u} s) (hne : (comap l atTop).NeBot) : (x : L) ∉ Bd (comap l atTop) s := by
  rintro ⟨a, b, hb, hab, o⟩
  obtain ⟨M, hM⟩ := o.bound
  obtain ⟨r, T, -, h⟩ := hA 0 b hb 0
  have hev : ∀ᶠ u in comap l atTop, max M (max T T0) < l u := tendsto_comap.eventually (eventually_gt_atTop _)
  obtain ⟨u, h1, h2⟩ := (hM.and hev).exists
  simp only [max_lt_iff] at h2
  have hx : s u x = u := hs.1 u h2.2.2
  have h3 := h (s u) (by rw [hx]; exact h2.2.1.trans_le (hl.le u))
  have h4 : 0 < ‖s u b‖ := norm_pos_iff.2 fun h0 => h3 (by simp [h0])
  have e : a = x * b := Subtype.ext hab.symm
  rw [e, map_mul, hx, norm_mul] at h1
  exact absurd (le_of_mul_le_mul_right h1 h4) (not_le.2 (h2.1.trans_le (hl.le u)))

theorem neBot_comap_atTop_inf_comap_atTop {l l' : ℂ → ℝ} (h : ∀ T : ℝ, ∃ u : ℂ, T ≤ l u ∧ T ≤ l' u) :
    (comap l atTop ⊓ comap l' atTop).NeBot := by
  choose f hf using h
  have : Tendsto f atTop (comap l atTop ⊓ comap l' atTop) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_atTop_mono (fun T => (hf T).1) tendsto_id),
      tendsto_comap_iff.2 (tendsto_atTop_mono (fun T => (hf T).2) tendsto_id)⟩
  exact this.neBot

theorem eventually_comap_atTop_inf {l l' : ℂ → ℝ} {T : ℝ} {p : ℂ → Prop} (h : ∀ u : ℂ, T < l u → T < l' u → p u) :
    ∀ᶠ u in comap l atTop ⊓ comap l' atTop, p u := by
  have h1 : ∀ᶠ u in comap l atTop, T < l u := tendsto_comap.eventually (eventually_gt_atTop _)
  have h2 : ∀ᶠ u in comap l' atTop, T < l' u := tendsto_comap.eventually (eventually_gt_atTop _)
  filter_upwards [h1.filter_mono inf_le_left, h2.filter_mono inf_le_right] with u a b using h u a b

theorem in_iff (hA : AvoidsLargeCircles R x) {l l' : ℂ → ℝ} (hl : IsHalfPlaneFunction l) (hl' : IsHalfPlaneFunction l') {T : ℝ} {s s' : ℂ → (R →ₐ[ℂ] ℂ)}
    (hs : CurveFundamentalGroupGenerators.Sec x {u : ℂ | T < l u} s) (hs' : CurveFundamentalGroupGenerators.Sec x {u : ℂ | T < l' u} s')
    (h : ∀ T : ℝ, ∃ u : ℂ, T ≤ l u ∧ T ≤ l' u) (he : ∀ u : ℂ, T < l u → T < l' u → s u = s' u) (z : L) :
    z ∈ Bd (comap l atTop) s ↔ z ∈ Bd (comap l' atTop) s' :=
  ⟨in_tr hA hl' hs' (neBot_comap_atTop_inf_comap_atTop h) (eventually_comap_atTop_inf he),
    in_tr hA hl hs (neBot_comap_atTop_inf_comap_atTop fun T => (h T).imp fun _ => And.symm) (eventually_comap_atTop_inf fun u a b => (he u b a).symm)⟩

end AbsoluteGrothendieck.PuncturedLineGroup.In
