import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
open Polynomial
open K

theorem eval_one_one (w : F2) : ev (1 : F2) 1 w = 1 :=
  ev_mem (⊥ : Subgroup F2) (by simp) (one_mem _) (one_mem _) w

theorem eval_of_commute_fx (C : ProfiniteBraidAction.Cen) {u : F2} (h : Commute u fx) : ev fx 1 u = u ∧ ev 1 fy u = 1 := by
  obtain ⟨k, rfl⟩ := C.1 u h
  simp [map_profinitePow, one_profinitePow]

theorem eval_of_commute_fy (C : ProfiniteBraidAction.Cen) {u : F2} (h : Commute u fy) : ev fx 1 u = 1 ∧ ev 1 fy u = u := by
  have h1 : Commute (ev fy fx u) fx := by simpa using h.map (ev fy fx)
  obtain ⟨k, hk⟩ := C.1 _ h1
  have h2 := congrArg (ev fy fx) hk
  rw [map_profinitePow, ev_map, ev_x, ev_y, ev_id] at h2
  subst h2
  simp [map_profinitePow, one_profinitePow]

theorem commute_of_inv_conj_eq {G : Type} [Group G] {c e h x : G}
    (H : (c * x * c⁻¹)⁻¹ = h * (e * x⁻¹ * e⁻¹) * h⁻¹) : Commute (c⁻¹ * h * e) x := by
  have H2 : c * x * c⁻¹ = (h * (e * x⁻¹ * e⁻¹) * h⁻¹)⁻¹ := by rw [← H, inv_inv]
  show _ = _
  calc c⁻¹ * h * e * x = c⁻¹ * (h * (e * x⁻¹ * e⁻¹) * h⁻¹)⁻¹ * h * e := by group
    _ = x * (c⁻¹ * h * e) := by rw [← H2]; group

theorem inner_of_commute_inversion (C : ProfiniteBraidAction.Cen) (m : M4) (α : F2 →ₜ* F2) (c d h : F2)
    (hx : α fx = c * fx * c⁻¹) (hy : α fy = d * fy * d⁻¹)
    (hP : ev fx 1 (d⁻¹ * c) = 1) (hQ : ev 1 fy (d⁻¹ * c) = 1)
    (H : ∀ w, α (io w) = h * io (α w) * h⁻¹) (w : F2) : α w = c * w * c⁻¹ := by
  have ix : io fx = fx⁻¹ := ev_x _ _
  have iy : io fy = fy⁻¹ := ev_y _ _
  have Hx := H fx
  have Hy := H fy
  rw [ix, map_inv, hx, map_mul, map_mul, map_inv, ix] at Hx
  rw [iy, map_inv, hy, map_mul, map_mul, map_inv, iy] at Hy
  obtain ⟨u1, u2⟩ := eval_of_commute_fx C (commute_of_inv_conj_eq Hx)
  obtain ⟨v1, v2⟩ := eval_of_commute_fy C (commute_of_inv_conj_eq Hy)
  have e : d⁻¹ * h * io d = (d⁻¹ * c) * (c⁻¹ * h * io c) * (io (d⁻¹ * c))⁻¹ := by
    rw [map_mul, map_inv]; group
  have p : ev fx 1 (io (d⁻¹ * c)) = 1 := by
    have := congrArg io hP
    rw [ev_map, ix, map_one] at this
    rw [io, ev_map, map_inv, map_inv, ev_x, ev_y, inv_one, this]
  have q : ev 1 fy (io (d⁻¹ * c)) = 1 := by
    have := congrArg io hQ
    rw [ev_map, iy, map_one] at this
    rw [io, ev_map, map_inv, map_inv, ev_x, ev_y, inv_one, this]
  rw [e] at v1 v2
  generalize c⁻¹ * h * io c = u at u1 u2 v1 v2
  obtain ⟨g, hg⟩ : ∃ g, g = d⁻¹ * c := ⟨_, rfl⟩
  rw [← hg] at hP hQ p q v1 v2
  rw [map_mul, map_mul, map_inv, hP, p, u1] at v1
  rw [map_mul, map_mul, map_inv, hQ, q, u2] at v2
  have u0 : u = 1 := by simpa using v1
  have g1 : g = 1 := m g (by
    have : g * (io g)⁻¹ = 1 := by simpa [u0] using v2.symm
    exact (mul_inv_eq_one.1 this).symm)
  have dc : d = c := inv_mul_eq_one.1 (hg.symm.trans g1)
  subst dc
  exact f2_ext α (cj d) hx hy w

theorem mk_l5 : l5 := by
  rintro C m α hx hy ⟨h, H⟩
  obtain ⟨c, hc⟩ := isConj_iff.1 hx
  obtain ⟨d, hd⟩ := isConj_iff.1 hy
  obtain ⟨g, hg⟩ : ∃ g, g = d⁻¹ * c := ⟨_, rfl⟩
  have a : Commute (ev fx 1 g) fx := (comm_ev (Commute.refl _) (Commute.one_right _) g).symm
  have b : Commute (ev 1 fy g) fy := (comm_ev (Commute.one_right _) (Commute.refl _) g).symm
  obtain ⟨a1, a2⟩ := eval_of_commute_fx C a
  obtain ⟨b1, b2⟩ := eval_of_commute_fy C b
  have e : (d * ev 1 fy g)⁻¹ * (c * (ev fx 1 g)⁻¹) = (ev 1 fy g)⁻¹ * g * (ev fx 1 g)⁻¹ := by
    generalize ev 1 fy g = s
    generalize ev fx 1 g = t
    rw [hg]; group
  refine ⟨c * (ev fx 1 g)⁻¹, inner_of_commute_inversion C m α _ (d * ev 1 fy g) h ?_ ?_ ?_ ?_ H⟩
  · rw [← hc, mul_assoc c _ fx, a.inv_left.eq]; group
  · rw [← hd, mul_assoc d _ fy, b.eq]; group
  · rw [e, map_mul, map_mul, map_inv, map_inv, a1, b1]; group
  · rw [e, map_mul, map_mul, map_inv, map_inv, a2, b2]; group

end PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
