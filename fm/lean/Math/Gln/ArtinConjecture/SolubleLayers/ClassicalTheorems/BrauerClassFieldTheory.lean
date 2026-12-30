import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.NormResidueSymbol
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.Main
theorem ArtinSoluble.ClassicalResults.brauer_proof (p : ℕ) [Fact p.Prime] : ∃ inv, ArtinSoluble.PoitouTate₃.IsBrauer p inv :=
  ⟨_, Brauer.isBrauer Brauer.Artin.symbols Brauer.nonempty_tower.some⟩
