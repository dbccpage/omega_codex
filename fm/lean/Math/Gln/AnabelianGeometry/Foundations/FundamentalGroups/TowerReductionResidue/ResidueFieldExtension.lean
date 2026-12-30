import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.UnadjustedReductionSteps

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def ResidueCompRingHom {L Y : Type} [Field L] [Field Y] (D : ValuationSubring Y) (f : L →+* Y)
    (hf : ∀ a, f a ∈ D) : L →+* IsLocalRing.ResidueField D :=
  (IsLocalRing.residue D).comp (f.codRestrict D.toSubring hf)

theorem residueCompRingHom_apply {L Y : Type} [Field L] [Field Y] (D : ValuationSubring Y)
    (f : L →+* Y) (hf : ∀ a, f a ∈ D) (a : L) :
    ResidueCompRingHom D f hf a = IsLocalRing.residue D ⟨f a, hf a⟩ := rfl

theorem comp_algebraMap_mem_of_comap_eq {L F M : Type} [Field L] [Field F] [Field M] [Algebra L F] [Algebra F M]
    {GA : ValuationSubring F} (B : ValuationSubring M) (hB : B.comap (algebraMap F M) = GA)
    (hG : ∀ a : L, algebraMap L F a ∈ GA) (a : L) :
    ((algebraMap F M).comp (algebraMap L F)) a ∈ B := by
  have : algebraMap L F a ∈ B.comap (algebraMap F M) := hB ▸ hG a
  exact this

end G
end PadicSections
