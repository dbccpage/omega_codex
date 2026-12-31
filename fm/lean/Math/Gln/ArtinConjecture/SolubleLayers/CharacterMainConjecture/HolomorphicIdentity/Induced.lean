import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Induced
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {χ η : Z.Twist L} {l l' : GQ → ℤ}

theorem IsAlgPt.wt (fixed : IsFixedField L.toSubgroup) (h : IsAlgPt B T χ l) (g) : B.wt χ g = l g := 
  let ⟨_, _, h⟩ := h; AlgebraicSequences₂.wt fixed h g

theorem IsAlgPt.mul (fixed : IsFixedField L.toSubgroup) (hT : IsLevel L T) (h : IsAlgPt B T χ l) (h' : IsAlgPt B T η l') :
    IsAlgPt B T (χ * η) (l + l') := let ⟨_, _, h⟩ := h; let ⟨_, _, k⟩ := h'; ⟨_, _, AlgebraicSequences₂.mul h k⟩

end ArtinSoluble.C.Mix.HolomorphicIdentity
