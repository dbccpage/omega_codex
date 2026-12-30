import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.PlaceRestriction

namespace PadicSections
namespace K

open B V

theorem ClPerf_proj : ValueOnPushforwardDivisor := by
  classical
  intro k F F' _ _ _ _ _ _ _ _ l f D c hstd a E z hz
  obtain ⟨cv, hcv, rfl⟩ := hz
  let cF : HPlace k F → k := fun P =>
    if h : ∃ P' ∈ E.support, c.res P' = P then cv h.choose else 1
  have hcF0 : ∀ P, cF P ≠ 0 := by
    intro P
    simp only [cF]
    split_ifs with h
    · exact (hcv _ h.choose_spec.1).2
    · exact one_ne_zero
  have hcFv : ∀ P' ∈ E.support, cF (c.res P') = cv P' := by
    intro P' hP'
    have h : ∃ P'' ∈ E.support, c.res P'' = c.res P' := ⟨P', hP', rfl⟩
    simp only [cF, dif_pos h]
    have h1 := (ClPerfRes_val c _ a _).1 (hcv _ h.choose_spec.1).1
    rw [h.choose_spec.2] at h1
    have h2 := (ClPerfRes_val c _ a _).1 (hcv _ hP').1
    exact ClPerfRes_uniq _ a _ _ h1 h2
  refine ⟨cF, ?_, ?_⟩
  · intro P hP
    have hsub := Finsupp.mapDomain_support (f := c.res) (s := E) hP
    rw [Finset.mem_image] at hsub
    obtain ⟨P', hP', rfl⟩ := hsub
    rw [hcFv P' hP']
    exact ⟨(ClPerfRes_val c _ a _).1 (hcv _ hP').1, (hcv _ hP').2⟩
  · show _ = (Finsupp.mapDomain c.res E).prod fun V n => cF V ^ n
    rw [Finsupp.prod_mapDomain_index (fun _ => zpow_zero _)
      (fun P m₁ m₂ => zpow_add₀ (hcF0 P) m₁ m₂)]
    exact Finsupp.prod_congr fun P' hP' => by rw [hcFv P' hP']

end K
end PadicSections
