import Gln.ArtinConjecture.GaloisFields.Statements.Germs.ContinuousLattice
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.JetResidueLattice

def LatticeBound : Prop := ∀ (U : At) (V : GermData U), FieldsAt U → Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  RedAt U ρ →
  letI : Algebra (OE U.S.E) A := ((algebraMap U.S.E A).comp (toE U.S.E)).toAlgebra
  ∃ (B : Subalgebra (OE U.S.E) A) (r' : ArtinSoluble.MatRep U.M.S.GkF (ZMod U.B.p) B), Module.Finite (OE U.S.E) B ∧
    (∀ b ∈ B, ∃ o : OE U.S.E, b - algebraMap (OE U.S.E) A o ∈ IsLocalRing.maximalIdeal A) ∧
    (∀ s (h : ArtinSoluble.ofSeq U.B.p s ∈ U.M.S.kF),
      (ρ s).val = Matrix.of fun a b : Fin U.B.p => ((r' ⟨_, h⟩ (a : ℕ) (b : ℕ) : B) : A)) ∧
    (∀ (i j : ZMod U.B.p) (n : ℕ) (x : U.M.S.GkF), ∀ᶠ x' in nhds x,
      r' x' i j - r' x i j ∈ Ideal.span {((U.B.p : B)) ^ n}) ∧
    ∀ g ∈ ArtinSoluble.inertiaOff (U.M.S.kF : Subgroup (ArtinSoluble.𝔾 U.B.p)) U.M.S.pR, r' g = 1

def LatAsmC : Prop := LatticeBound → LatticeC

end ArtinGalois.JetResidueLattice
