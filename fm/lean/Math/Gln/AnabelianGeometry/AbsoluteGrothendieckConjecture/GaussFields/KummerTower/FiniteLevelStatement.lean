import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Statement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def isKummerDualGenerators (S : gaussFieldSetting p CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (m0 : ℕ)
    (s : Fin S.g → isometricAutFixing S.FF) : Prop :=
  ∀ i j, κ i (s j) = if i = j then (p : ℤ_[p]) ^ m0 else 0

def dualGeneratorsFixLevelAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ → ∀ (m0 : ℕ) (s : Fin S.g → isometricAutFixing S.FF), isKummerDualGenerators S κ m0 s → ∀ j,
      (∀ a ∈ rootTowerLevel S r m0, (s j).1 a = a) ∧
      ∀ i k, (s j).1 (r i (m0 + k)) = (if i = j then ε k else 1) * r i (m0 + k)

def rootMonomialDecompositionAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ r : Fin S.g → ℕ → CC, isGaussVariableRootSystem S r → ∀ (m k : ℕ), ∀ c ∈ baseRootTowerLevel S r (m + k),
    ∃ v : (Fin S.g → Fin (p ^ k)) → CC, (∀ b, v b ∈ baseRootTowerLevel S r m) ∧
      c = ∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) * v b

def eulerExpansionTowerAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ r : Fin S.g → ℕ → CC, isGaussVariableRootSystem S r → ∀ (n : ℕ), ∀ a ∈ rootTowerLevel S r n,
    ∃ c : ℕ → CC, (∀ i, c i ∈ baseRootTowerLevel S r n ∧ ‖c i‖ ≤ ‖a‖) ∧
      S.de * a = ∑ i ∈ Finset.range S.F.natDegree, c i * S.x ^ i

def ComponentMapOfInputsAt (S : gaussFieldSetting p CC) : Prop :=
  kummerImageIndexBoundAt S → rootMonomialDecompositionAt S → eulerExpansionTowerAt S →
    hasComponentMapAtLevel S (Nat.log p S.F.natDegree)

def dualGeneratorsFixLevel.{u} : Prop := forAllGaussFieldSettings.{u} dualGeneratorsFixLevelAt
def rootMonomialDecomposition.{u} : Prop := forAllGaussFieldSettings.{u} rootMonomialDecompositionAt
def eulerExpansionTower.{u} : Prop := forAllGaussFieldSettings.{u} eulerExpansionTowerAt
def ComponentMapOfInputs.{u} : Prop := forAllGaussFieldSettings.{u} ComponentMapOfInputsAt

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
