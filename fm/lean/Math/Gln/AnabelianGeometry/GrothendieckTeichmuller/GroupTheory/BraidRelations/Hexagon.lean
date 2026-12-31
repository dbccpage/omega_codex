import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open K

theorem th_th (w : F2) : ev fy fx (ev fy fx w) = w := by rw [ev_map]; simp [ev_id]

theorem cen_y (h : Cen) {g : F2} (c : Commute g fy) : ∃ k, zp fy k = g := by
  obtain ⟨k, hk⟩ := h.1 (ev fy fx g) (by simpa using c.map (ev fy fx))
  exact ⟨k, by rw [← th_th g, ← hk, map_profinitePow]; simp⟩

theorem cen_1 (h : Cen) {g : F2} (c : ∀ w, w = g * w * g⁻¹) : g = 1 := by
  have c' : ∀ w, Commute g w := fun w => mul_inv_eq_iff_eq_mul.1 (c w).symm
  obtain ⟨j, hj⟩ := h.1 g (c' _)
  obtain ⟨k, hk⟩ := cen_y h (c' fy)
  have := congrArg (ev fx 1) (hj.trans hk.symm)
  rw [← hj]
  simpa [map_profinitePow, one_profinitePow] using this

theorem zp_ev {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] (g : P) (j k : ProfiniteInt₃) (w : F2) :
    zp g (ev j k w) = ev (zp g j) (zp g k) w := ev_map (Hat.lift (zpowersHom P g)) j k w

theorem decomp (h : F2) : ∃ j k, ∃ f ∈ (commutator F2).topologicalClosure,
    h = zp fy j * f * zp fx k := by
  let N := (commutator F2).topologicalClosure
  have : N.Normal := Subgroup.is_normal_topologicalClosure _
  have cl : IsClosed (N : Set F2) := Subgroup.isClosed_topologicalClosure _
  let π : F2 →ₜ* F2 ⧸ N := ⟨QuotientGroup.mk' N, continuous_quot_mk⟩
  have k : ∀ a, π a = 1 ↔ a ∈ N := fun a => QuotientGroup.eq_one_iff a
  have c : ∀ a b, Commute (π a) (π b) := fun a b => by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, k]
    exact Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  let q : F2 →ₜ* F2 ⧸ N := ⟨⟨⟨fun w => π (ev 1 fy w) * π (ev fx 1 w), by simp⟩, fun a b => by
      simp only [map_mul]; exact (c _ _).mul_mul_mul_comm _ _⟩,
    (π.continuous.comp (ev 1 fy).continuous).mul (π.continuous.comp (ev fx 1).continuous)⟩
  have e : π h = π (ev 1 fy h) * π (ev fx 1 h) := f2_ext π q
    (by show _ = π _ * π _; simp) (by show _ = π _ * π _; simp) h
  refine ⟨ev 1 o h, ev o 1 h, (ev 1 fy h)⁻¹ * h * (ev fx 1 h)⁻¹, (k _).1 ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, map_inv, e]; group
  · rw [zp_ev, zp_ev, profinitePow_one, profinitePow_one, zp_o_eq_self, zp_o_eq_self]; group

theorem act_x (m f) : act m f fx = lp fx m := ev_x _ _
theorem act_y (m f) : act m f fy = f⁻¹ * lp fy m * f := ev_y _ _
theorem comm_lp {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] {g a : P} (h : Commute g a) (m : ProfiniteInt₃) : Commute g (lp a m) :=
  ((commute_profinitePow_right h m).mul_right (commute_profinitePow_right h m)).mul_right h

theorem hexagon_of_conj_relations (hC : Cen) (m : ProfiniteInt₃) (f u v : F2) (der : f ∈ (commutator F2).topologicalClosure)
    (b : Function.Bijective (act m f))
    (h1 : ∀ w, ev fy fx (act m f w) = u * act m f (ev fy fx w) * u⁻¹)
    (h2 : ∀ w, ev fy (fx * fy)⁻¹ (act m f w) = v * act m f (ev fy (fx * fy)⁻¹ w) * v⁻¹) :
    HexagonConditions m f := by
  have cx : ∀ g, Commute g (lp fx m) → Commute g fx := fun g c => by
    obtain ⟨g, rfl⟩ := b.2 g
    obtain ⟨k, rfl⟩ := hC.1 g (b.1 (by rw [map_mul, map_mul, act_x]; exact c))
    rw [map_profinitePow, act_x]
    exact (commute_profinitePow_right (comm_lp (Commute.refl _) m) k).symm
  have cy : ∀ g, lp fy m = g * (f⁻¹ * lp fy m * f) * g⁻¹ → ∃ k, g = zp fy k * f := fun g c => by
    have c' : Commute (g * f⁻¹) (lp fy m) := by
      show _ = lp fy m * _
      nth_rw 2 [c]; group
    have := (cx _ (by simpa [lp_map] using c'.map (ev fy fx))).map (ev fy fx)
    obtain ⟨k, hk⟩ := cen_y hC (g := g * f⁻¹) (by simpa [th_th] using this)
    exact ⟨k, by rw [hk]; group⟩
  have d1 : ∀ a : F2, ev a 1 f = 1 := fun a => ev_der (Commute.one_right a) der
  have d2 : ∀ a : F2, ev 1 a f = 1 := fun a => ev_der (Commute.one_left a) der
  obtain ⟨j, hj⟩ := cy u (by simpa [act_x, act_y, lp_map] using h1 fx)
  obtain ⟨k, hk⟩ := hC.1 (ev fy fx f * u) (cx _ (by
    have := h1 fy
    simp only [act_x, act_y, lp_map, map_mul, map_inv, ev_y] at this
    show _ = lp fx m * _
    calc _ = ev fy fx f * (u * lp fx m * u⁻¹) * u := by group
      _ = _ := by rw [← this]; group))
  have j1 : zp fy j = 1 := by
    have := congrArg (ev 1 fy) hk
    simpa [hj, map_profinitePow, ev_map, one_profinitePow, d1, d2, eq_comm] using this
  rw [j1, one_mul] at hj
  subst hj
  have two : ev fy fx u * u = 1 := by
    have := congrArg (ev fx 1) hk
    rw [← hk]
    simpa [map_profinitePow, ev_map, d1, d2] using this
  obtain ⟨i, hi⟩ := cy v (by simpa [act_x, act_y, lp_map] using h2 fx)
  set O := ev fy (fx * fy)⁻¹ with hO
  have Oz : O (fx * fy)⁻¹ = fx := by simp [hO]
  have Oy : O fy = (fx * fy)⁻¹ := by simp [hO]
  have O2 : ∀ w, O (O w) = ev (fx * fy)⁻¹ fx w := fun w => by
    nth_rw 2 [hO]; rw [ev_map, Oz, Oy]
  have O3 : ∀ w, O (O (O w)) = w := fun w => by
    rw [O2 w, ev_map, Oz]; simp [hO, ev_id]
  have c3 : O (O v) * O v * v = 1 := cen_1 hC fun w => by
    obtain ⟨w, rfl⟩ := b.2 w
    nth_rw 1 [← O3 (act m u w)]
    simp only [h2, map_mul, map_inv, O3]; group
  let T := (ev fy fx).comp O
  have Tx : T fx = fx := by simp [T, hO]
  have T2 : ∀ w, T (T w) = fx⁻¹ * w * fx⁻¹⁻¹ :=
    f2_ext (T.comp T) (cj fx⁻¹) (by simp [Tx]) (by simp [T, hO, mul_assoc])
  have h3 : ∀ w, T (act m u w) = zp fx i * act m u (T w) * (zp fx i)⁻¹ := fun w => by
    have : ev fy fx v = zp fx i * u⁻¹ := by
      rw [hi, map_mul, map_profinitePow, ev_y, eq_inv_of_mul_eq_one_left two]
    show ev fy fx (O _) = _ * act m u (ev fy fx (O w)) * _
    rw [h2, map_mul, map_mul, map_inv, h1, this]; group
  have c4 : fx * zp fx i * zp fx i * (lp fx m)⁻¹ = 1 := cen_1 hC fun w => by
    obtain ⟨w, rfl⟩ := b.2 w
    have := T2 (act m u w)
    simp only [h3, map_mul, map_inv, map_profinitePow, Tx, T2, act_x] at this
    calc _ = fx * (fx⁻¹ * act m u w * fx⁻¹⁻¹) * fx⁻¹ := by group
      _ = _ := by rw [← this]; group
  have im : i = m := hC.2 i m 2 two_pos (by
    have := congrArg (ev o 1) (mul_inv_eq_one.1 c4)
    simp only [lp, map_mul, map_profinitePow, ev_x, generator_profinitePow] at this
    rw [(profiniteInt_commute (m * m) o).eq, mul_assoc] at this
    simpa [pow_two] using this)
  subst im
  refine ⟨der, mul_eq_one_comm.1 two, ?_, b⟩
  rw [hi] at c3
  simp only [map_mul O, map_profinitePow, Oy, Oz, O2] at c3
  calc _ = (zp fx i)⁻¹ * 1 * zp fx i := by rw [← c3]; simp only [mul_assoc, inv_mul_cancel_left, hO]
    _ = 1 := by group

theorem hexagonOf_holds : HexagonOf := by
  rintro hC m e b c ⟨u, h1⟩ ⟨v, h2⟩
  obtain ⟨c, hc⟩ := isConj_iff.1 c
  have ey : e fy = u⁻¹ * ev fy fx c * lp fy m * (u⁻¹ * ev fy fx c)⁻¹ := by
    have := h1 fx
    rw [← hc] at this
    simp only [map_mul, map_inv, lp_map, ev_x] at this
    calc _ = u⁻¹ * (u * e fy * u⁻¹) * u := by group
      _ = _ := by rw [← this]; group
  obtain ⟨j, k, f, der, hf⟩ := decomp ((u⁻¹ * ev fy fx c)⁻¹ * c)
  have kx := (comm_lp (commute_profinitePow_right (Commute.refl fx) k).symm m).eq
  have ky := (comm_lp (commute_profinitePow_right (Commute.refl fy) j).symm m).eq
  have E : ∀ w, e w = (c * (zp fx k)⁻¹) * act m f w * (c * (zp fx k)⁻¹)⁻¹ :=
    f2_ext e ((cj _).comp (act m f)) (by
      show _ = _ * act m f fx * _
      rw [act_x, ← hc]
      calc _ = c * (zp fx k)⁻¹ * (zp fx k * lp fx m) * c⁻¹ := by group
        _ = _ := by rw [kx]; group) (by
      show _ = _ * act m f fy * _
      rw [act_y, ey]
      generalize u⁻¹ * ev fy fx c = a at *
      calc _ = c * (a⁻¹ * c)⁻¹ * lp fy m * (a⁻¹ * c) * c⁻¹ := by group
        _ = c * (zp fy j * f * zp fx k)⁻¹ * (lp fy m * zp fy j) * f * zp fx k * c⁻¹ := by
          rw [hf]; group
        _ = _ := by rw [← ky]; group)
  generalize c * (zp fx k)⁻¹ = t at E
  have tr : ∀ (a : F2 →ₜ* F2) (u : F2), (∀ w, a (e w) = u * e (a w) * u⁻¹) → ∀ w,
      a (act m f w) = ((a t)⁻¹ * u * t) * act m f (a w) * ((a t)⁻¹ * u * t)⁻¹ := fun a u h w => by
    have := h w
    simp only [E, map_mul, map_inv] at this
    calc _ = (a t)⁻¹ * (a t * a (act m f w) * (a t)⁻¹) * a t := by group
      _ = _ := by rw [this]; group
  refine ⟨f, t, hexagon_of_conj_relations hC m f _ _ der ?_ (tr _ u h1) (tr _ v h2), E⟩
  have : ⇑e = MulAut.conj t ∘ act m f := funext E
  rw [this] at b
  exact (Function.Bijective.of_comp_iff' (MulAut.conj t).bijective _).1 b

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
