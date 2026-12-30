import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
import Gln.ArtinConjecture.AllFields.BaseChange.Units.FullLevel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WildClassExtensionModP
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinAllFields.Gal
open ArtinAllFields.EF.RankInduction₂ (WildPrime)

variable {p : ℕ} [Fact p.Prime]

theorem full_of {E : ImagQuad p} {F : Fld E} (hF : F.F1) {S : F.Lev} (hS : S.L1) : S.Full :=
  ⟨⟨E.v, ⟨1, one_mem _, one_smul ..⟩, hF _ E.v_mem⟩, ⟨E.star.v, E.star_P ▸ ⟨1, one_mem _, one_smul ..⟩, hF _ E.star.v_mem⟩, hS⟩

theorem wild_mem {E : ImagQuad p} {F : Fld E} (S : F.Lev) (v : WildPrime F) : v.1 ∈ S.primes :=
  (S.mem_primes).2 (S.isLevel.pPlaces_subset v.2)

theorem wild_not_deep {E : ImagQuad p} {F : Fld E} (v : WildPrime F) : ¬ v.1.place.IsDeep F.G :=
  fun d => d.1.not_mem_pPlaces v.2


end ArtinAllFieldsProofs.WildClassExtensionModP
