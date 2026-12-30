import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.GoodFields
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open RamanujanSelberg

namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local
open GeneralLinearForms.SpinorDefinitions (kv)

def AllLocalFields : Prop := ∀ (p : Nat.Primes) (F : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] F →
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (v : Pl K) (ι : kv v →+* PadicAlgCl p), Topology.IsEmbedding ι ∧ Set.range ι = F ∧ GoodFieldModel.GoodField K ∧
    ∃ a, ∃ (ε : Deligne.Constants) (par : Map v (ι.comp (algebraMap K (kv v)))), Deligne.IsArtinMap _ v a ∧ Deligne.IsDeligneLanglands ε ∧ IsCorrespondence a ε par

theorem allLocalFields_of [Footing] (good : ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N], IsGalois ℚ N → Group.IsSolvable Gal(N/ℚ) → GoodFieldModel.GoodField K) :
    AllLocalFields := fun p F hF => by
  obtain ⟨K, _, _, v, ι, e, r, hv, N, _, _, _, g, s⟩ := s_everyField p F hF
  obtain ⟨a, ha, -⟩ := ((Deligne.endClassOf.2 K).1 p _ v hv).1
  obtain ⟨ε, hε, -⟩ := Deligne.endConstantsOf
  obtain ⟨par, h, -⟩ := s_correspondence K p _ v a ε (good K N g s) ha hε
  exact ⟨K, _, ‹_›, v, ι, e, r, good K N g s, a, ε, par, ha, hε, h⟩

end GeneralLinearForms.LocalBijection
