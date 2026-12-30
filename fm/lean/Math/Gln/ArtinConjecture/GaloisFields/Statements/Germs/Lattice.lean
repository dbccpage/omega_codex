import Gln.ArtinConjecture.GaloisFields.Statements.Germs.ProjectorUpToConjugation
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.JetResidueLattice

def FieldsAt (U : At) : Prop := ∀ s ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F), ArtinSoluble.ofSeq U.B.p s ∈ U.M.S.kF

def Fields : Prop := ∀ U : At, FieldsAt U

def RedAt (U : At) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A] (ρ : (ℕ → G) → GL (Fin U.B.p) A) : Prop :=
  ∀ g ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F), ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b, ∃ o : OE U.S.E,
    o - (U.r₀ (g n)).val a b ∈ Ideal.span {(U.B.p : OE U.S.E) ^ j} ∧
    (ρ g).val a b - algebraMap U.S.E A ⟨o, o.2.1⟩ ∈ IsLocalRing.maximalIdeal A

def ReadOn (U : At) {R : Type} [CommRing R] (r : ArtinSoluble.MatRep U.M.S.GkF (ZMod U.B.p) R)
    (ρ₀ : (ℕ → G) → GL (Fin U.B.p) R) : Prop :=
  ∀ s (h : ArtinSoluble.ofSeq U.B.p s ∈ U.M.S.kF), (ρ₀ s).val = Matrix.of fun a b : Fin U.B.p => r ⟨_, h⟩ (a : ℕ) (b : ℕ)

def Resid (U : At) (A₀ : CompleteNoetherianLocalAlgebra U.S.E) (ρ₀ : (ℕ → G) → GL (Fin U.B.p) A₀.R) : Prop :=
  ∀ g ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F), Cong (IsLocalRing.maximalIdeal A₀.R) (ρ₀ g).val (sg U.B.p A₀.R (ultralimitQuadraticCharacter U.S.s g))

structure IntModel (U : At) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A]
    (ρ : (ℕ → G) → GL (Fin U.B.p) A) (A₀ : CompleteNoetherianLocalAlgebra U.S.E) (f : A₀.R →+* A)
    (r : ArtinSoluble.MatRep U.M.S.GkF (ZMod U.B.p) A₀.R) (ρ₀ : (ℕ → G) → GL (Fin U.B.p) A₀.R) : Prop where
  scal : ∀ o : OE U.S.E, f (algebraMap (OE U.S.E) A₀.R o) = algebraMap U.S.E A ⟨o, o.2.1⟩
  rep : r.IsRep A₀.R U.M.S.pR
  read : ReadOn U r ρ₀
  eq : ∀ g ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F), ρ g = Matrix.GeneralLinearGroup.map f (ρ₀ g)
  resid : Resid U A₀ ρ₀

def Residue : Prop := ∀ (U : At) (V : GermData U), FieldsAt U → Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  ∃ X : GL (Fin U.B.p) A, RedAt U fun s => X * ρ s * X⁻¹

def Lattice : Prop := ∀ (U : At) (V : GermData U), FieldsAt U → Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  RedAt U ρ → ∃ (A₀ : CompleteNoetherianLocalAlgebra U.S.E) (f : A₀.R →+* A) (r : ArtinSoluble.MatRep U.M.S.GkF (ZMod U.B.p) A₀.R)
    (ρ₀ : (ℕ → G) → GL (Fin U.B.p) A₀.R), IntModel U ρ A₀ f r ρ₀

def Levels : Prop := ∀ U : At, FieldsAt U → ∀ (A₀ : CompleteNoetherianLocalAlgebra U.S.E) (r : ArtinSoluble.MatRep U.M.S.GkF (ZMod U.B.p) A₀.R)
  (ρ₀ : (ℕ → G) → GL (Fin U.B.p) A₀.R), r.IsRep A₀.R U.M.S.pR → ReadOn U r ρ₀ → Resid U A₀ ρ₀ → IsContinuousLimitLift U.S U.Q ρ₀

def Proj : Prop := ∀ (U : At) (V : GermData U), FieldsAt U → Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  InertiaProjectorFormConjugate U V π ρ → RedAt U ρ → ∀ (A₀ : CompleteNoetherianLocalAlgebra U.S.E) (f : A₀.R →+* A) (r : ArtinSoluble.MatRep U.M.S.GkF (ZMod U.B.p) A₀.R)
    (ρ₀ : (ℕ → G) → GL (Fin U.B.p) A₀.R), IntModel U ρ A₀ f r ρ₀ →
  ∃ ρ₀' : (ℕ → G) → GL (Fin U.B.p) A₀.R, (∀ g ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F), ρ₀' g = ρ₀ g) ∧
    ∀ i, ∃ e₀, IsProj (ρ₀' fun n => (U.Q n).φ i) e₀ ∧
      (ρ fun n => (U.Q n).τ i).val = 1 + (π ((GermOf U V).δ i) - 1) • e₀.map f

def Asm : Prop := Fields → Residue → Lattice → Levels → Proj → ImpAt_latticeb

end ArtinGalois.JetResidueLattice
