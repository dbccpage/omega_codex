import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalError
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.Homomorphisms
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.DualNumberNormalField
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble Gal

theorem exists_gamma {p : ℕ} [Fact p.Prime] (D : Setting p) :
    ∃ γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1, ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1 := by
  have key : ∀ v : DistinguishedWildPrimes D, ∃ g : Dec v.1.1, g.1.1 ∈ v.1.1.place.I ∧ D.K.ε g.1 ≠ 1 := by
    intro v
    obtain ⟨z, hz, hne⟩ := ArtinSoluble.C.Lev.exists_eps_ne_one D.K.K v.1.2
    refine ⟨⟨z, Subgroup.mem_subgroupOf.2 (Place.I_le_D _ hz)⟩, hz, fun h => hne ?_⟩
    have h' : (eps p z : ℤ_[p]) = 1 := by
      have := congrArg (fun u : ℤ_[p]ˣ => (u : ℤ_[p])) h
      simpa [Fld.ε] using this
    rw [h', PadicInt.coe_one, sub_self]
  choose γ hγ using key
  exact ⟨γ, hγ⟩

end ArtinAllFieldsProofs.DualNumberNormalField
