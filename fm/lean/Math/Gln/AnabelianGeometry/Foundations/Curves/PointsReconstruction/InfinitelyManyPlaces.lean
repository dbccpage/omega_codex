import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.ZeroOfNonconstant

namespace PadicSections
namespace G
open B

theorem exists_place_valuation_sub_constant_lt_one {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {x : F}
    (hx : Transcendental k x) (c : k) :
    ∃ V : HPlace k F, V.1.valuation (x - algebraMap k F c) < 1 := by
  have hne : x - algebraMap k F c ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    exact hx (h ▸ isAlgebraic_algebraMap c)
  have hh : (x - algebraMap k F c)⁻¹ ∉ Set.range (algebraMap k F) := by
    rintro ⟨a, ha⟩
    apply hx
    have : x = algebraMap k F (a⁻¹ + c) := by
      rw [map_add, map_inv₀, ha, inv_inv, sub_add_cancel]
    exact this ▸ isAlgebraic_algebraMap _
  obtain ⟨V, hVk, hV⟩ := AInfH1_exists (k := k) hh
  have hVt : V ≠ ⊤ := fun e => hV (e ▸ ValuationSubring.mem_top _)
  exact ⟨⟨V, hVk, hVt⟩, AInfH1_lt V hV⟩

theorem aInf_holds : InfinitelyManyPlaces := by
  intro k F _ _ _ _ hF
  obtain ⟨x, hx, -⟩ := hF.2.1
  choose P hP using exists_place_valuation_sub_constant_lt_one (k := k) (F := F) hx
  refine Infinite.of_injective P fun c d hcd => ?_
  by_contra hne
  have hc := hP c
  have hd := hP d
  rw [hcd] at hc
  have h1 := AInfH1_const (P d).1 (P d).2.1 (sub_ne_zero.2 hne)
  have : algebraMap k F (c - d) = (x - algebraMap k F d) - (x - algebraMap k F c) := by
    rw [map_sub]; ring
  rw [this] at h1
  have := (P d).1.valuation.map_sub (x - algebraMap k F d) (x - algebraMap k F c)
  rw [h1] at this
  exact absurd (lt_of_le_of_lt this (max_lt hd hc)) (lt_irrefl 1)

end G
end PadicSections
