import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Uniformisation.Germ
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']

theorem exists_isUnif {𝔾 : Grp k p} (Y : CoverType 𝔾 X.ι X.Φ X.conn) : ∃ ev, IsUnif X Y ev := by
  classical
  exact ⟨fun _ _ => FT.ev Y, ⟨FT.ev_mem Y, FT.ev_const Y, FT.ev_add Y, FT.ev_mul Y,
    fun h a b l => FT.ev_le Y h ((norm_nonneg _).trans (l 0 ⟨b, fun _ _ _ => rfl⟩)) ⟨_, a, b, fun u m => .of_forall fun _ => l u m⟩,
    FT.ev_comap Y⟩, FT.ev_shift Y, FT.ev_taylor Y⟩

end ArtinSoluble.Z.K.ResidueDiscCover
