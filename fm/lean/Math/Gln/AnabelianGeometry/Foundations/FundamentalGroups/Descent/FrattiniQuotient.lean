import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FrattiniImage

namespace PadicSections
namespace G
namespace FrattiniQuotient

open FrattiniFrame DatumProjection FrattiniSeriesMap

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem map_closure_mk (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G)) (H : Subgroup G) :
    H.topologicalClosure.map (QuotientGroup.mk' N) = H.map (QuotientGroup.mk' N) := by
  refine le_antisymm ?_ (Subgroup.map_mono (Subgroup.le_topologicalClosure H))
  rintro _ ⟨x, hx, rfl⟩
  have ho : IsOpen ((fun y => x⁻¹ * y) ⁻¹' (N : Set G)) := hN.preimage (continuous_const_mul x⁻¹)
  have hxo : x ∈ (fun y => x⁻¹ * y) ⁻¹' (N : Set G) := by
    simp only [Set.mem_preimage, inv_mul_cancel]; exact N.one_mem
  obtain ⟨h, hh1, hh2⟩ := mem_closure_iff.1 hx _ ho hxo
  exact ⟨h, hh2, (QuotientGroup.eq.2 hh1).symm⟩

theorem frattiniSeries_map_quotient_mk (l : ℕ) (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G)) :
    ∀ j, (frattiniSeries₂ G l j).map (QuotientGroup.mk' N) = (groupFrattiniSeries G l j).map (QuotientGroup.mk' N)
  | 0 => rfl
  | j + 1 => by
    rw [frattiniSeries_succ_eq_topologicalClosure, groupFrattiniSeries_succ, map_closure_mk N hN,
      Subgroup.map_normalClosure _ _ (QuotientGroup.mk'_surjective N),
      Subgroup.map_normalClosure _ _ (QuotientGroup.mk'_surjective N), ← gen_image, ← gen_image,
      ← Subgroup.coe_map, ← Subgroup.coe_map, frattiniSeries_map_quotient_mk l N hN j]

theorem mem_map_mk {K : Type} [Group K] (N H : Subgroup K) [N.Normal] (hNH : N ≤ H) (g : K) :
    QuotientGroup.mk' N g ∈ H.map (QuotientGroup.mk' N) ↔ g ∈ H := by
  constructor
  · rintro ⟨h, hh, he⟩
    have : h⁻¹ * g ∈ N := QuotientGroup.eq.1 he
    simpa using H.mul_mem hh (hNH this)
  · intro hg; exact ⟨g, hg, rfl⟩

theorem nu_key {Q : Type} [Group Q] (l M : ℕ) (N : Subgroup G) [N.Normal]
    (hN : IsOpen (N : Set G)) (φ : G →* Q) (hφ : groupFrattiniSeries G l M ≤ φ.ker) (h1 : N ≤ φ.ker) :
    frattiniSeries₂ G l M ≤ φ.ker := by
  intro x hx
  have hx' : QuotientGroup.mk' N x ∈ (groupFrattiniSeries G l M).map (QuotientGroup.mk' N) := by
    rw [← frattiniSeries_map_quotient_mk l N hN]; exact ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := hx'
  have hyx : y⁻¹ * x ∈ N := QuotientGroup.eq.1 he
  have : x = y * (y⁻¹ * x) := by group
  rw [this]
  exact φ.ker.mul_mem (hφ hy) (h1 hyx)

end FrattiniQuotient
end G
end PadicSections
