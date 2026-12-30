import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinTypes.RocheCover
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LocalHeckeOperator
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

def leadingPrincipalMinor₂ {x : LocalCorrespondence.LF} {N : ℕ} (g : GL (Fin N) x.K) (i : ℕ) (h : i ≤ N) : x.K :=
  (Matrix.of fun a b : Fin i => g.1 (Fin.castLE h a) (Fin.castLE h b)).det

def leadingMinorCharacter {x : LocalCorrespondence.LF} {N : ℕ} (C : Fin N → (x.Kˣ →* ℂˣ)) (g : GL (Fin N) x.K) : ℂ :=
  ∏ i : Fin N, ArtinGalois.PrincipalSeriesJacquet.cK (C i) (leadingPrincipalMinor₂ g (i.val + 1) i.isLt / leadingPrincipalMinor₂ g i.val i.isLt.le)

def SameInertialClassToralIntegral : Prop := LocalCorrespondence.LLC → ∀ (B : Base) (D : Datum B) (c : Coef B), D.SatisfiesStandingConditions →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ φ0 : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ0 → ArtinGalois.Aut.Sph φ0 → Toral w φ0 → IcO c w φ0 →
  ∃ C : Fin D.N → ((LocalCorrespondence.lf w).Kˣ →* ℂˣ),
    (∀ i (u : (LocalCorrespondence.lf w).Kˣ), Valued.v (u : (LocalCorrespondence.lf w).K) = 1 → ∃ o : c.O, B.iC ((o : c.O) : Ql B.p) = ((C i u : ℂˣ) : ℂ)) ∧
    (∀ σ0, ArtinGalois.Aut.Loc w φ0 σ0 → ArtinGalois.PrincipalSeriesJacquet.Con C σ0) ∧
    ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ∀ σ, ArtinGalois.Aut.Loc w φ σ →
      (SameInertialClass w φ φ0 ↔ ∃ C', ArtinGalois.PrincipalSeriesJacquet.Con C' σ ∧ UnitsEq C C')

def RocheTypeIdempotentValues : Prop := ∀ (x : LocalCorrespondence.LF) (N n : ℕ) (ϖ : x.Kˣ), RamanujanSelberg.Unif x.v ϖ → 1 ≤ n → ∀ C : Fin N → (x.Kˣ →* ℂˣ), CondLe C n ϖ →
  ∃ (e : GL (Fin N) x.K → ℂ) (R : Finset (GL (Fin N) x.K)) (M : ℕ), 0 < M ∧
    (∀ g u u', u ∈ PrincipalCongruenceSubgroup₃ x N n ϖ → u' ∈ PrincipalCongruenceSubgroup₃ x N n ϖ → e (u * g * u') = e g) ∧
    (∀ r ∈ R, e r ≠ 0) ∧ (∀ y, e y ≠ 0 → ∃! r, r ∈ R ∧ r⁻¹ * y ∈ PrincipalCongruenceSubgroup₃ x N n ϖ) ∧
    (∀ y, ∑ r ∈ R, e r * e (r⁻¹ * y) = e y) ∧ (∀ y, e y ≠ 0 → y ∈ RocheGroup x N ϖ C) ∧
    (∀ y ∈ RocheGroup x N ϖ C, (M : ℂ) * e y * leadingMinorCharacter C y = 1) ∧
    ∀ (σ : LocalCorrespondence.Irr x N) (v : σ.V), v ∈ FixedVectorsOfSet σ (PrincipalCongruenceSubgroup₃ x N n ϖ) →
      (∀ j ∈ RocheGroup x N ϖ C, σ.π j (∑ r ∈ R, e r • σ.π r v) = leadingMinorCharacter C j • ∑ r ∈ R, e r • σ.π r v) ∧
      ((∀ j ∈ RocheGroup x N ϖ C, σ.π j v = leadingMinorCharacter C j • v) → ∑ r ∈ R, e r • σ.π r v = v)

def RocheTypeDetection : Prop := ∀ (x : LocalCorrespondence.LF) (N n : ℕ) (ϖ : x.Kˣ), RamanujanSelberg.Unif x.v ϖ → 1 ≤ n → ∀ C : Fin N → (x.Kˣ →* ℂˣ), CondLe C n ϖ →
  Grouped C → ∀ σ : LocalCorrespondence.Irr x N, σ.Generic →
    ((∃ v : σ.V, v ≠ 0 ∧ ∀ j ∈ RocheGroup x N ϖ C, σ.π j v = leadingMinorCharacter C j • v) ↔ ∃ C', ArtinGalois.PrincipalSeriesJacquet.Con C' σ ∧ UnitsEq C C')

def BernTypeW0 : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.SatisfiesStandingConditions →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w →
  (∀ g : GL (Fin D.N) (w.adicCompletion D.K), g ∈ Ucg (D := D) w ↔ (∀ i j, Valued.v (g.1 i j) ≤ 1) ∧ Valued.v g.1.det = 1) →
  ∀ φ0 : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ0 → Toral w φ0 → IcO c w φ0 →
  ∃ (e : GL (Fin D.N) (w.adicCompletion D.K) → c.O) (k : ℕ),
    (∀ g u u', u ∈ Ucg (D := D) w → u' ∈ Ucg (D := D) w → e (u * g * u') = e g) ∧
    (∃ R : Finset (GL (Fin D.N) (w.adicCompletion D.K)), (∀ x ∈ R, e x ≠ 0) ∧ ∀ y, e y ≠ 0 → ∃! x, x ∈ R ∧ x⁻¹ * y ∈ Ucg (D := D) w) ∧
    (∀ R : Finset (GL (Fin D.N) (w.adicCompletion D.K)), (∀ x ∈ R, e x ≠ 0) → (∀ y, e y ≠ 0 → ∃! x, x ∈ R ∧ x⁻¹ * y ∈ Ucg (D := D) w) →
      (∀ y, ∑ x ∈ R, e x * e (x⁻¹ * y) = (B.p : c.O) ^ k * e y) ∧
      ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ∀ σ, ArtinGalois.Aut.Loc w φ σ →
        (¬ SameInertialClass w φ φ0 → ∀ v ∈ FixedVectorsOfSet σ (Ucg (D := D) w), ∑ x ∈ R, B.iC ((e x : c.O) : Ql B.p) • σ.π x v = 0) ∧
        (SameInertialClass w φ φ0 → FixedVectorsOfSet σ (Ucg (D := D) w) ≠ ⊥ →
          ∃ v ∈ FixedVectorsOfSet σ (Ucg (D := D) w), ∑ x ∈ R, B.iC ((e x : c.O) : Ql B.p) • σ.π x v ≠ 0)) ∧
    ∀ g : FiniteAdelicGL₁₁ D, (∀ w', ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g = 1) → (∀ w', w' ≠ w → D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g ∈ Ucg (D := D) w') →
      ∀ x ∈ DescendedBasicLattice c W0, (((e (atW D w g) : c.O) : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D g)) x ∈ DescendedBasicLattice c W0

def BernTypeJ3 : Prop := RocheTypeIdempotentValues → RocheTypeDetection → CondBd → SameInertialClassToralIntegral → BernTypeW0 → ArtinGalois.CuspidalCohomologyInputs.GenIn → LocalCorrespondence.LLC → BernTypeW
end ArtinGalois.Fam
