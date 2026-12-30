import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.IntegralCombinations

noncomputable section

namespace PadicSections
namespace K

open B V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem finrank_reductionSpan_le (G : GoodRed E O F Fb) : RDimCut_Upper G := by
  classical
  intro L hL
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent (IsLocalRing.ResidueField O)
    (G.red '' {f : F | f ∈ L ∧ f ∈ G.A})
  have hlift : ∀ y : t, ∃ f : F, (f ∈ L ∧ f ∈ G.A) ∧ G.red f = y := fun y => hts y.2
  choose ℓ hℓ hℓr using hlift
  have hgood : RDimCut_Good G ℓ := by
    refine ⟨fun y => (hℓ y).2, ?_⟩
    have : (fun y => G.red (ℓ y)) = ((↑) : t → Fb) := funext hℓr
    rw [this]; exact hli
  have hE : LinearIndependent E ℓ := goodFamily_linearIndependent G hgood
  let ℓ' : t → L := fun y => ⟨ℓ y, (hℓ y).1⟩
  have hE' : LinearIndependent E ℓ' := LinearIndependent.of_comp L.subtype hE
  haveI : Finite t := hE'.finite
  haveI : Fintype t := Fintype.ofFinite t
  have hsp : ReductionSpan G L = Submodule.span (IsLocalRing.ResidueField O) t := by
    unfold ReductionSpan; exact hspan.symm
  have hfd : FiniteDimensional (IsLocalRing.ResidueField O) (ReductionSpan G L) := by
    rw [hsp]; exact FiniteDimensional.span_of_finite _ (Set.toFinite t)
  refine ⟨hfd, ?_⟩
  rw [hsp, finrank_span_set_eq_card hli, Set.toFinset_card]
  exact hE'.fintype_card_le_finrank

end K
end PadicSections
