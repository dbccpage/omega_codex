import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.PrimeDescent.Main
noncomputable section
namespace ArtinAllFields.EisensteinLadder.LinkLocus
open ArtinSoluble Iwasawa IsLocalRing Fld BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ} {S T U : F.Lev}

theorem exists_larger_level_normal_comap {A} (hF : F.IsBase (n + 1) A) {𝔭 : Ideal (Gal.wildLev F).Λ} (h : IsPlain _ 𝔭) :
    HoldsAtLargerLevel (Gal.wildLev F) fun T _ => ∀ V, T ≤ V → V.IsDeep → Spares _ V 𝔭 → Normal (𝔭.comap (down (Gal.wildLev_le V))) := by
  have := h.prime
  exact ArtinAllFieldsProofs.DeterminantalIdealHeight.eventually_normal_top hF h

end ArtinAllFields.EisensteinLadder.LinkLocus
