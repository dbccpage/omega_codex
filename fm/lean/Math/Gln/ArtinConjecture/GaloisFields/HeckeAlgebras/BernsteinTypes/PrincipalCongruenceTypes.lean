import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinTypes.Statements
import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LocalHeckeOperator
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

section ty
variable {x : LocalCorrespondence.LF} {N : ℕ}

def PrincipalCongruenceSubgroup₃ (x : LocalCorrespondence.LF) (N n : ℕ) (ϖ : x.Kˣ) : Set (GL (Fin N) x.K) :=
  {g | ∀ i j, Valued.v (g.1 i j - (1 : Matrix (Fin N) (Fin N) x.K) i j) ≤ Valued.v ((ϖ : x.K) ^ n)}

def IwahoriTypeSubgroup (x : LocalCorrespondence.LF) (N n : ℕ) (ϖ : x.Kˣ) : Set (GL (Fin N) x.K) :=
  {g | (∀ i j, Valued.v (g.1 i j) ≤ 1) ∧ (∀ i j, j < i → Valued.v (g.1 i j) ≤ Valued.v ((ϖ : x.K) ^ n)) ∧ Valued.v g.1.det = 1}

def diagonalCharacterProduct (C : Fin N → (x.Kˣ →* ℂˣ)) (g : GL (Fin N) x.K) : ℂ := ∏ i, ArtinGalois.PrincipalSeriesJacquet.cK (C i) (g.1 i i)

def CondLe (C : Fin N → (x.Kˣ →* ℂˣ)) (n : ℕ) (ϖ : x.Kˣ) : Prop :=
  ∀ i (u : x.Kˣ), Valued.v ((u : x.K) - 1) ≤ Valued.v ((ϖ : x.K) ^ n) → C i u = 1

def UnitsEq (C C' : Fin N → (x.Kˣ →* ℂˣ)) : Prop :=
  ∃ p : Equiv.Perm (Fin N), ∀ i (u : x.Kˣ), Valued.v (u : x.K) = 1 → C' i u = C (p i) u
end ty

def TypeIdempotent : Prop := ∀ (x : LocalCorrespondence.LF) (N n : ℕ) (ϖ : x.Kˣ), RamanujanSelberg.Unif x.v ϖ → 1 ≤ n → ∀ C : Fin N → (x.Kˣ →* ℂˣ), CondLe C n ϖ →
  ∃ (e : GL (Fin N) x.K → ℂ) (R : Finset (GL (Fin N) x.K)) (M : ℕ), 0 < M ∧
    (∀ g u u', u ∈ PrincipalCongruenceSubgroup₃ x N n ϖ → u' ∈ PrincipalCongruenceSubgroup₃ x N n ϖ → e (u * g * u') = e g) ∧
    (∀ r ∈ R, e r ≠ 0) ∧ (∀ y, e y ≠ 0 → ∃! r, r ∈ R ∧ r⁻¹ * y ∈ PrincipalCongruenceSubgroup₃ x N n ϖ) ∧
    (∀ y, ∑ r ∈ R, e r * e (r⁻¹ * y) = e y) ∧ (∀ y, e y ≠ 0 → y ∈ IwahoriTypeSubgroup x N n ϖ ∧ ∃ q : ℕ, 0 < q ∧ ((M : ℂ) * e y) ^ q = 1) ∧
    ∀ (σ : LocalCorrespondence.Irr x N) (v : σ.V), v ∈ FixedVectorsOfSet σ (PrincipalCongruenceSubgroup₃ x N n ϖ) →
      (∀ j ∈ IwahoriTypeSubgroup x N n ϖ, σ.π j (∑ r ∈ R, e r • σ.π r v) = diagonalCharacterProduct C j • ∑ r ∈ R, e r • σ.π r v) ∧
      ((∀ j ∈ IwahoriTypeSubgroup x N n ϖ, σ.π j v = diagonalCharacterProduct C j • v) → ∑ r ∈ R, e r • σ.π r v = v)

def TypeDetection : Prop := ∀ (x : LocalCorrespondence.LF) (N n : ℕ) (ϖ : x.Kˣ), RamanujanSelberg.Unif x.v ϖ → 1 ≤ n → ∀ C : Fin N → (x.Kˣ →* ℂˣ), CondLe C n ϖ →
  ∀ σ : LocalCorrespondence.Irr x N, σ.Generic →
    ((∃ v : σ.V, v ≠ 0 ∧ ∀ j ∈ IwahoriTypeSubgroup x N n ϖ, σ.π j v = diagonalCharacterProduct C j • v) ↔ ∃ C', ArtinGalois.PrincipalSeriesJacquet.Con C' σ ∧ UnitsEq C C')

def CondBd : Prop := ∀ (x : LocalCorrespondence.LF) (N n : ℕ) (ϖ : x.Kˣ), RamanujanSelberg.Unif x.v ϖ → 1 ≤ n → ∀ (C : Fin N → (x.Kˣ →* ℂˣ)) (σ : LocalCorrespondence.Irr x N),
  ArtinGalois.PrincipalSeriesJacquet.Con C σ → FixedVectorsOfSet σ (PrincipalCongruenceSubgroup₃ x N n ϖ) ≠ ⊥ → CondLe C n ϖ

def SameInertialClassToral : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B), D.SatisfiesStandingConditions →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ φ0 : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ0 → Toral w φ0 → IcO c w φ0 →
  ∃ C : Fin D.N → ((LocalCorrespondence.lf w).Kˣ →* ℂˣ), (∀ σ0, ArtinGalois.Aut.Loc w φ0 σ0 → ArtinGalois.PrincipalSeriesJacquet.Con C σ0) ∧
    ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ∀ σ, ArtinGalois.Aut.Loc w φ σ →
      (SameInertialClass w φ φ0 ↔ ∃ C', ArtinGalois.PrincipalSeriesJacquet.Con C' σ ∧ UnitsEq C C')

def BernTypeJ : Prop := TypeIdempotent → TypeDetection → CondBd → SameInertialClassToral → BernTypeW
def HeckeLocalNonzeroOfCohomology : Prop := PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → TwistedLocalIntegrality → GelfandKazhdanDuality → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) →
  ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ArtinGalois.CuspidalCohomologyInputs.GenIn → ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → HeckeLocalNonzero
end ArtinGalois.Fam
