import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Support
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stage
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Units.Basis
namespace ArtinAllFields.Top
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev}

theorem d_pos (F : Fld E) : 0 < F.d := let ⟨_, h⟩ := F.deg_st.exists; h ▸ Fintype.card_pos

theorem card_uBasis (hS : S.Large) {r : ℕ} {b : Fin (r + 1) → S.H} (hb : S.IsUBasis b) : r + 1 = F.d + S.primes.card :=
  Pat.UnitBasis.card_basis hS.toFull hb
end ArtinAllFields.Top
