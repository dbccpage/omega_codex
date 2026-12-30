import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries

namespace PadicSections.GrothendieckTeichmullerTheory

theorem FiniteOrderEnumeration.sort {I : Type} [Finite I] (o : I ↪ ℝ) :
    ∃ e : Fin (Nat.card I) ≃ I, StrictMono (o ∘ e) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let : LinearOrder I := LinearOrder.lift' o o.injective
  let f : Fin (Nat.card I) ≃o I := Fintype.orderIsoFinOfCardEq I Nat.card_eq_fintype_card.symm
  refine ⟨f.toEquiv, ?_⟩
  intro a b hab
  exact f.strictMono hab

end PadicSections.GrothendieckTeichmullerTheory
