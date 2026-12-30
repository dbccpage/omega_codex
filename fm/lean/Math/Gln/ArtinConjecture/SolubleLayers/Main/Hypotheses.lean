import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.RegularPoint
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Main
import Gln.ArtinConjecture.SolubleLayers.Main.AxisData
import Gln.ArtinConjecture.SolubleLayers.Main.LargeScalars
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.SecondIdentityFromFirst
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.TotallyComplex
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.InvolutionAxis
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
import Gln.ArtinConjecture.SolubleLayers.Main.Periods
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.OrdinaryMainConjecture
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.TameTorusMainConjecture
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardData
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Statement
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ContinuousModels
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.ExactReciprocity
namespace ArtinSoluble.Main
section
variable {p : ℕ} [Fact p.Prime] {Bz : Z.Base p} {F : Z.Flip Bz}

theorem Part.Z_period (B : ArtinGalois.Fam.Base) : ∃ Bz : Z.Base B.p, Bz.Fits ∧ Bz.IsStd := Periods.exists_base B
theorem Part.Z_coeffs (Bz : Z.Base p) : Nonempty (Z.Coeffs Bz) := Z.nonempty_coeffs Bz
variable (p) in
noncomputable def kzero : ℕ := sInf {k₀ | ∀ (Bz : Z.Base p) (F : Z.Flip Bz), Bz.IsStd → F.IsStd → T.TotallyComplexCase F k₀}
end

def Cond.steep (k₀ : ∀ (p : ℕ) [Fact p.Prime], ℕ) : Cond := fun p _ d1 _ _ d4 _ _ _ d8 => d8.Spread ∧ k₀ p ≤ d4.κ ∧ BoundaryDataConstruction.Second d1
end ArtinSoluble.Main
