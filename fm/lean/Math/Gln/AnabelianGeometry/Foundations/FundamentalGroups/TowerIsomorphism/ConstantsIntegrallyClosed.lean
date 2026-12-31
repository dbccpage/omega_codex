import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerIsomorphism.Reduction

noncomputable section

namespace PadicSections
namespace G

section
variable {k M : Type} [Field k] [Field M]

theorem isIntegrallyClosedIn_range_of_isAlgClosed [IsAlgClosed k] (f : k →+* M) :
    IsIntegrallyClosedIn f.range M := by
  rw [Subring.isIntegrallyClosedIn_iff]
  intro x hx
  obtain ⟨p, hpm, hp⟩ := hx
  let e : k ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => f.injective (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let _ : Algebra k M := f.toAlgebra
  have hint : IsIntegral k x := by
    refine ⟨p.map (e.symm : f.range →+* k), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap k M).comp (e.symm : f.range →+* k) = algebraMap f.range M := by
      ext r
      show f (e.symm r) = (r : M)
      have : e (e.symm r) = r := e.apply_symm_apply r
      exact congrArg Subtype.val this
    rw [hc]; exact hp
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
  exact minpoly.mem_range_of_degree_eq_one k x hd

end

theorem memAllPlacesConstant_holds : MemAllPlacesConstant := by
  intro k L A _ _ _ _ _ l hk x hx
  let f : k →+* maximalProLExtension k L A l := (algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L)
  by_contra hne
  have hxR : x ∉ f.range := by
    rintro ⟨c, hc⟩
    exact hne ⟨c, hc.symm⟩
  have := isIntegrallyClosedIn_range_of_isAlgClosed f
  obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  have hV : V ≠ ⊤ := by
    rintro rfl
    exact hxV (ValuationSubring.mem_top x)
  let W : fullTowerPlace k L A l := ⟨V, hV, fun c => hRV ⟨c, rfl⟩⟩
  exact hxV (hx W)

end G
end PadicSections

end
