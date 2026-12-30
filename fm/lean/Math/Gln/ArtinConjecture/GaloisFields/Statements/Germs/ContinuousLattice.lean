import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LatticeResidue
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ContinuousModels
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice ArtinGalois.BNodes33
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.JetResidueLattice

def ImpAt_latticec : Prop := ∀ (U : At) (V : GermData U), Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  InertiaProjectorFormConjugate U V π ρ → ∃ ρ', IsRhoOf U V π ρ' ∧ IsContinuousIntegralSeedLift U.S A U.Q U.r₀ (fun i => π ((GermOf U V).δ i)) ρ'

def LatticeC : Prop := ∀ (U : At) (V : GermData U), FieldsAt U → Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  RedAt U ρ → ∃ (A₀ : CompleteNoetherianLocalAlgebra U.S.E) (f : A₀.R →+* A) (r : ArtinSoluble.MatRep U.M.S.GkF (ZMod U.B.p) A₀.R)
    (ρ₀ : (ℕ → G) → GL (Fin U.B.p) A₀.R), IntModel U ρ A₀ f r ρ₀ ∧ Module.Finite (OE U.S.E) (A₀.R ⧸ RingHom.ker f)

def ContinuousLatticeAssembly : Prop := Fields → Residue → LatticeC → Levels → Proj → ImpAt_latticec

end ArtinGalois.JetResidueLattice
