import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidRelations.Hexagon

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open K

theorem cycOf_holds : CycOf := by
  intro hC hU m f hx P _ _ _ _ _ β ρ d χ hc ht hd he hk hχ
  have un : ∀ g a : P, Commute g (lp a m) → Commute g a := fun g a c => by
    obtain ⟨k, e⟩ := hU m f hx P a
    rw [← e]; exact commute_profinitePow_right c k
  have un' : ∀ g : F2, Commute g (lp fx m) → Commute g fx := fun g c => by
    obtain ⟨k, e⟩ := hU m f hx F2 fx
    rw [← e]; exact commute_profinitePow_right c k
  have dJ : ∀ k w, d k (ev (ρ (k - 1)) (ρ (k + 1)) w) = w := fun k w => by
    rw [ev_map, (hd k).1, (hd k).2, ev_id]
  have cJ : ∀ k w, Commute (ρ k) (ev (ρ (k - 1)) (ρ (k + 1)) w) := fun k w =>
    comm_ev (by simpa using (hc (k - 1)).symm) (hc k) w
  have x1 : ∀ k c, χ k (zp (ρ k) c) = c := fun k c => by
    rw [map_profinitePow, hχ, if_pos rfl]; exact generator_profinitePow c
  have x0 : ∀ k l c, k ≠ l → χ k (zp (ρ l) c) = 1 := fun k l c h => by
    rw [map_profinitePow, hχ, if_neg h, one_profinitePow]
  have xf : ∀ k a b, χ k (ev a b f) = 1 := fun k a b => by
    rw [ev_map]; exact ev_der (profiniteInt_commute _ _) hx.der
  have xc : ∀ k g a, χ k (g * a * g⁻¹) = χ k a := fun k g a => by
    rw [map_mul, map_mul, map_inv]; exact (profiniteInt_commute _ _).mul_inv_cancel
  have step : ∀ k g, g * β (ρ k) * g⁻¹ = lp (ρ k) m → ∃ u,
      (∀ x, d k (g * β x * g⁻¹) = u * act m f (d k x) * u⁻¹) ∧
      ∀ g', g' = ev (ρ (k - 1)) (ρ (k + 1)) (f * u⁻¹) * g →
        g' * β (ρ k) * g'⁻¹ = lp (ρ k) m ∧ g' * β (ρ (k + 1)) * g'⁻¹ = lp (ρ (k + 1)) m := by
    intro k g h
    obtain ⟨u, hu⟩ := he k
    have hu' : ∀ x, d k (g * β x * g⁻¹) = (d k g * u) * act m f (d k x) * (d k g * u)⁻¹ :=
      fun x => by rw [map_mul, map_mul, map_inv, hu]; group
    refine ⟨_, hu', fun g' e => ?_⟩
    generalize d k g * u = v at *
    have c := (comm_lp (cJ k (f * v⁻¹)).symm m).eq
    have h1 : g' * β (ρ k) * g'⁻¹ = lp (ρ k) m := by
      rw [e]
      generalize ev (ρ (k - 1)) (ρ (k + 1)) (f * v⁻¹) = t at *
      calc _ = t * (g * β (ρ k) * g⁻¹) * t⁻¹ := by group
        _ = _ := by rw [h, c]; group
    refine ⟨h1, ?_⟩
    have c1 : Commute (g' * β (ρ (k + 1)) * g'⁻¹) (ρ k) := un _ _ (by
      rw [← h1]; exact ((hc k).symm.map β).map (cj g'))
    obtain ⟨a, ha⟩ := hk k (g' * β (ρ (k + 1)) * g'⁻¹ * (lp (ρ (k + 1)) m)⁻¹) (by
      have := hu' (ρ (k + 1))
      rw [(hd k).2, act_y] at this
      simp only [map_mul, map_inv] at this
      simp only [e, map_mul (d k), map_inv (d k), dJ, lp_map, (hd k).2]
      calc _ = f * v⁻¹ * (d k g * d k (β (ρ (k + 1))) * (d k g)⁻¹) * v * f⁻¹ * (lp fy m)⁻¹ := by
            group
        _ = _ := by rw [this]; group) (c1.mul_left (comm_lp (hc k) m).symm.inv_left)
    obtain ⟨b, hb⟩ := isConj_iff.1 (ht (k + 1))
    have := congrArg (χ k) ha
    rw [x1, map_mul, xc, ← hb, xc, map_inv, mul_inv_cancel] at this
    rw [this, profinitePow_one] at ha
    exact mul_inv_eq_one.1 ha.symm
  have st : ∀ a k b g, a = k - 1 → b = k + 1 →
      g * β (ρ a) * g⁻¹ = lp (ρ a) m ∧ g * β (ρ k) * g⁻¹ = lp (ρ k) m → ∃ c g',
      g' = ev (ρ a) (ρ b) f * zp (ρ a) c * g ∧
        g' * β (ρ k) * g'⁻¹ = lp (ρ k) m ∧ g' * β (ρ b) * g'⁻¹ = lp (ρ b) m := by
    rintro a k b g rfl rfl ⟨h1, h2⟩
    obtain ⟨u, hu, h⟩ := step k g h2
    have := hu (ρ (k - 1))
    rw [h1, lp_map, (hd k).1, act_x] at this
    obtain ⟨c, e⟩ := hC.1 u⁻¹ (un' u (mul_inv_eq_iff_eq_mul.1 this.symm)).inv_left
    exact ⟨c, _, rfl, h _ (by rw [map_mul, ← e, map_profinitePow, ev_x])⟩
  obtain ⟨b, hb⟩ := isConj_iff.1 (ht 0).symm
  obtain ⟨u, -, h⟩ := step 0 b hb
  have f0 := h _ rfl
  generalize ev (ρ (0 - 1)) (ρ (0 + 1)) (f * u⁻¹) * b = g0 at f0
  rw [zero_add] at f0
  obtain ⟨c0, g1, e1, f1⟩ := st 0 1 2 g0 (by decide) (by decide) f0
  obtain ⟨c1, g2, e2, f2⟩ := st 1 2 3 g1 (by decide) (by decide) f1
  obtain ⟨c2, g3, e3, f3⟩ := st 2 3 4 g2 (by decide) (by decide) f2
  obtain ⟨c3, g4, e4, f4⟩ := st 3 4 0 g3 (by decide) (by decide) f3
  obtain ⟨c4, g5, e5, f5⟩ := st 4 0 1 g4 (by decide) (by decide) f4
  have cc : ∀ k, g0 * β (ρ k) * g0⁻¹ = lp (ρ k) m → g5 * β (ρ k) * g5⁻¹ = lp (ρ k) m →
      Commute (g5 * g0⁻¹) (ρ k) := fun k p q => un _ _ (by
    show _ = lp (ρ k) m * _
    nth_rw 1 [← p]; rw [← q]; group)
  have d01 : d 0 (ρ 1) = fy := by simpa using (hd 0).2
  have c01 : Commute (ρ 0) (ρ 1) := by simpa using hc 0
  have c12 : Commute (ρ 1) (ρ 2) := hc 1
  obtain ⟨j, hj⟩ := cen_y hC (g := d 0 (g5 * g0⁻¹)) (d01 ▸ (cc 1 f0.2 f5.2).map (d 0))
  obtain ⟨i, hi⟩ := hk 0 (g5 * g0⁻¹ * (zp (ρ 1) j)⁻¹)
    (by rw [map_mul, map_inv, map_profinitePow, d01, hj, mul_inv_cancel])
    ((cc 0 f0.1 f5.1).mul_left (commute_profinitePow_right c01 j).symm.inv_left)
  have E : zp (ρ 0) i * zp (ρ 1) j = ev (ρ 4) (ρ 1) f * zp (ρ 4) c4 * (ev (ρ 3) (ρ 0) f *
      zp (ρ 3) c3) * (ev (ρ 2) (ρ 4) f * zp (ρ 2) c2) * (ev (ρ 1) (ρ 3) f * zp (ρ 1) c1) *
      (ev (ρ 0) (ρ 2) f * zp (ρ 0) c0) := by rw [hi, e5, e4, e3, e2, e1]; group
  have r0 := congrArg (χ 0) E
  have r1 := congrArg (χ 1) E
  have r2 := congrArg (χ 2) E
  have r3 := congrArg (χ 3) E
  have r4 := congrArg (χ 4) E
  simp (disch := decide) only [map_mul, x1, xf, x0, one_mul, mul_one] at r0 r1 r2 r3 r4
  rw [← r2, ← r3, ← r4, r0, r1] at E
  simp only [profinitePow_one, mul_one] at E
  have k1 := (commute_profinitePow_right (comm_ev c01.symm c12 f).symm c1).eq
  have k2 := (commute_profinitePow_right (commute_profinitePow_right c01.symm c0).symm c1).eq
  apply mul_right_cancel (b := zp (ρ 0) c0 * zp (ρ 1) c1)
  rw [one_mul]; nth_rw 2 [E]; rw [k2]
  simp only [mul_assoc]
  rw [← mul_assoc (ev (ρ 0) (ρ 2) f), k1, mul_assoc]

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
