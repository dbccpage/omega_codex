import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.TameCharacters
import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.ZetaPurityStatements

namespace PadicSections
namespace G

open Classical B ProSigmaTower

def TowerHomologyPremises (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] (ps : primeToPTower k L A p ≃+* primeToPTower k L A p)
    [MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)] (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)) :
    Prop :=
  TowerConverseHypotheses p q g ps ∧ IsTowerGroupData (q := q) ps V

def TowerLefschetzCondition : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ N : Subgroup (primeToPGaloisGroup k L A p), IsOpen (N : Set (primeToPGaloisGroup k L A p)) →
    ∀ (g₀ : primeToPGaloisGroup k L A p) (j : ℕ), 1 ≤ j → N.map (semidirectConj₂ V.ph g₀ j) = N →
      ∃ P : Polynomial ℤ, LefschetzCondition V.p V.q V.c V.ph V.Ph N g₀ j P

def TowerWeilCondition : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ N : Subgroup (primeToPGaloisGroup k L A p), IsOpen (N : Set (primeToPGaloisGroup k L A p)) →
    ∀ (g₀ : primeToPGaloisGroup k L A p) (j : ℕ), 1 ≤ j → ∀ P : Polynomial ℤ,
      LefschetzCondition V.p V.q V.c V.ph V.Ph N g₀ j P → HasWeilReciprocalRoots (V.q ^ j) P

def TowerPolynomialGenusCondition : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ N : Subgroup (primeToPGaloisGroup k L A p), IsOpen (N : Set (primeToPGaloisGroup k L A p)) →
    ∀ (g₀ : primeToPGaloisGroup k L A p) (j : ℕ), 1 ≤ j → ∀ P : Polynomial ℤ,
      LefschetzCondition V.p V.q V.c V.ph V.Ph N g₀ j P → ∃ gN : ℕ, HasDegreeLeadingCoeff (V.q ^ j) gN P

def TowerResidueCondition : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ N : Subgroup (primeToPGaloisGroup k L A p), IsOpen (N : Set (primeToPGaloisGroup k L A p)) → ResidueCondition V.p V.c N

def TowerEpsilonCondition : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ (l : ℕ) (_ : Fact l.Prime), l ≠ p →
    ∀ (N : Subgroup (primeToPGaloisGroup k L A p)) (j : ℕ), V.Lev N j → ∀ (gN : ℕ) (P : Polynomial ℤ),
      LefschetzCondition V.p V.q V.c V.ph V.Ph N 1 j P → HasDegreeLeadingCoeff (V.q ^ j) gN P →
      ∀ D : V.LevelResidueFieldData N j (PadicAlgCl l), (∀ ch' ∈ D.A.CC, ∃ T, IsIdeleCharConductor ch' T) → EpsilonCondition D.A gN

def TowerHomologyConverse : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ (l : ℕ) (_ : Fact l.Prime), l ≠ p → NonabelianHondaTateHomologyHypotheses V l

def TowerHomologyConverseOfParts : Prop :=
  TowerLefschetzCondition → TowerWeilCondition → TowerPolynomialGenusCondition → TowerResidueCondition → TowerEpsilonCondition → TowerHomologyConverse

end G
end PadicSections
