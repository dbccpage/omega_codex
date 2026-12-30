import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_quotient_continuousMulEquiv_of_surjective {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group H] [TopologicalSpace H] [T2Space H]
    (ρ : G →* H) (hc : Continuous ρ) (hs : Function.Surjective ρ) (J : Subgroup G) [J.Normal]
    (hJ : ρ.ker = J) :
    ∃ eb : G ⧸ J ≃ₜ* H, ∀ g : G, eb (QuotientGroup.mk g) = ρ g := by
  let e0 := QuotientGroup.quotientKerEquivOfSurjective ρ hs
  let e1 := QuotientGroup.quotientMulEquivOfEq hJ.symm
  let e : G ⧸ J ≃* H := e1.trans e0
  have he : ∀ g : G, e (QuotientGroup.mk g) = ρ g := fun g => rfl
  have hcont : Continuous e := by
    rw [(QuotientGroup.isQuotientMap_mk J).continuous_iff]
    have : (e ∘ QuotientGroup.mk) = ρ := funext he
    rw [this]; exact hc
  let hm := hcont.homeoOfEquivCompactToT2 (f := e.toEquiv)
  exact ⟨⟨e, hcont, hm.symm.continuous⟩, he⟩

end G
end PadicSections

end
