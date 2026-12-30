import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
namespace ArtinSoluble.D
variable {p : ℕ} [Fact p.Prime] {D : Fields p}

def Statement (Y : Fam D) : Prop := ∀ A : Y.Jet, P.IsCrys (D.low.H 1) (P.ofMatrix (Y.rep D.low A.x ∘ D.low.loc 1))

end ArtinSoluble.D
