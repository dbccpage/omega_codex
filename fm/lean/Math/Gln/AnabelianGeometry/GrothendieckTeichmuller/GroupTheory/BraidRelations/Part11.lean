import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

theorem UnOf_holds : BraidActionImplication3 := by
  intro m f hx P _ _ _ _ _ g
  obtain ⟨w, hw⟩ := hx.bij.2 fx
  have h1 : ev g 1 (act m f w) = g := by rw [hw, ev_x]
  have h2 : ev g 1 (act m f w) = ev (lp g m) 1 w := by
    unfold act
    have e1 : ev g 1 (f⁻¹ * lp fy m * f) = 1 := by
      rw [map_mul, map_mul, map_inv, lp_map, ev_y]
      simp [lp, one_profinitePow]
    rw [ev_map, lp_map, ev_x, e1]
  have h3 : zp (lp g m) (ev o 1 w) = ev (lp g m) 1 w := by
    have e := ev_map (Hat.lift (zpowersHom P (lp g m))) o 1 w
    rw [map_one] at e
    exact e.trans (by rw [show Hat.lift (zpowersHom P (lp g m)) o = zp (lp g m) o from rfl, zp_o_eq_self])
  exact ⟨ev o 1 w, by rw [h3, ← h2, h1]⟩

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
