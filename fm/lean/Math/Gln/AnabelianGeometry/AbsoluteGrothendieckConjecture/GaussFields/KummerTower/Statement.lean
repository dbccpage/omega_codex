import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Statement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def isGaussVariableRootSystem (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) : Prop :=
  ∀ i, isCompatiblePowRoots p (S.y i) (r i)

def baseRootTowerLevel (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (m : ℕ) : Set CC :=
  closure (Subfield.closure ((S.C' : Set CC) ∪ Set.range (fun i => r i m)) : Set CC)

def baseRootTowerLimit (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) : Set CC :=
  closure (Subfield.closure
    ((S.C' : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2)) : Set CC)

def rootTowerLevel (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (m : ℕ) : Set CC :=
  closure (Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun i => r i m)) : Set CC)

def rootTowerLimit (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) : Set CC :=
  closure (Subfield.closure
    ((S.FF : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2)) : Set CC)

def rootMonomial {g : ℕ} (r : Fin g → ℕ → CC) (n : ℕ) (b : Fin g → ℕ) : CC :=
  ∏ i, r i n ^ b i

def gaussPropertyAllLevelsAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ r : Fin S.g → ℕ → CC, isGaussVariableRootSystem S r → ∀ (m : ℕ) (P : MvPolynomial (Fin S.g) S.C'),
    ‖MvPolynomial.eval₂ S.C'.subtype (fun i => r i m) P‖ = mvPolynomialGaussNorm P

def rootMonomialOrthonormalPolyAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ r : Fin S.g → ℕ → CC, isGaussVariableRootSystem S r → ∀ (m k : ℕ)
    (Q : (Fin S.g → Fin (p ^ k)) → MvPolynomial (Fin S.g) S.C'),
    ‖∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) *
        MvPolynomial.eval₂ S.C'.subtype (fun i => r i m) (Q b)‖ =
      ((Finset.univ.sup fun b => ((Q b).support.sup fun e => ‖(((Q b).coeff e : S.C') : CC)‖₊)
        : NNReal) : ℝ)

def rootMonomialOrthonormalAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ r : Fin S.g → ℕ → CC, isGaussVariableRootSystem S r → ∀ (m k : ℕ)
    (v : (Fin S.g → Fin (p ^ k)) → CC), (∀ b, v b ∈ baseRootTowerLevel S r m) →
    ‖∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) * v b‖ =
      ((Finset.univ.sup fun b => ‖v b‖₊ : NNReal) : ℝ)

def kummerImageSubgroup {K : Subfield CC} {g : ℕ} (κ : Fin g → isometricAutFixing K → ℤ_[p]) :
    AddSubgroup (Fin g → ℤ_[p]) :=
  AddSubgroup.closure (Set.range fun σ i => κ i σ)

def kummerImageIndexBoundAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ → (kummerImageSubgroup κ).index ≠ 0 ∧ (kummerImageSubgroup κ).index ≤ S.F.natDegree

def KummerDualGeneratorsOfIndexBoundAt (S : gaussFieldSetting p CC) : Prop :=
  p ^ Nat.log p S.F.natDegree ≤ S.F.natDegree ∧
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ → (kummerImageSubgroup κ).index ≠ 0 → (kummerImageSubgroup κ).index ≤ S.F.natDegree →
    ∃ s : Fin S.g → isometricAutFixing S.FF, ∀ i j,
      κ i (s j) = if i = j then (p : ℤ_[p]) ^ Nat.log p S.F.natDegree else 0

def minpolyCoeffTowerLevelAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ r : Fin S.g → ℕ → CC, isGaussVariableRootSystem S r →
    ∃ q : Polynomial CC, q.Monic ∧ (∀ n, q.coeff n ∈ baseRootTowerLevel S r (Nat.log p S.F.natDegree)) ∧
      q.eval S.x = 0 ∧ ∀ q' : Polynomial CC, q' ≠ 0 → (∀ n, q'.coeff n ∈ baseRootTowerLimit S r) →
        q'.eval S.x = 0 → q.natDegree ≤ q'.natDegree

def componentMapExistsAt (S : gaussFieldSetting p CC) : Prop :=
  ∃ m0 : ℕ, p ^ m0 ≤ S.F.natDegree ∧
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∃ (s : Fin S.g → isometricAutFixing S.FF) (R : CC → CC),
      (∀ i j, κ i (s j) = if i = j then (p : ℤ_[p]) ^ m0 else 0) ∧
      (∀ a ∈ rootTowerLimit S r, R a ∈ rootTowerLimit S r) ∧
      (∀ a ∈ rootTowerLimit S r, ∀ b ∈ rootTowerLimit S r, R (a + b) = R a + R b) ∧
      (∀ j, ∀ a ∈ rootTowerLimit S r, R ((s j).1 a) = R a) ∧
      (∀ a ∈ S.FF, R a = a) ∧
      (∀ a ∈ rootTowerLimit S r, ‖S.de * R a‖ ≤ ‖a‖)

def forAllGaussFieldSettings.{u} (Q : ∀ {p : ℕ} [Fact p.Prime] {CC : Type u} [NontriviallyNormedField CC],
    gaussFieldSetting p CC → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC), Q S

def gaussPropertyAllLevels.{u} : Prop := forAllGaussFieldSettings.{u} gaussPropertyAllLevelsAt
def rootMonomialOrthonormalPoly.{u} : Prop := forAllGaussFieldSettings.{u} rootMonomialOrthonormalPolyAt
def rootMonomialOrthonormal.{u} : Prop := forAllGaussFieldSettings.{u} rootMonomialOrthonormalAt
def kummerImageIndexBound.{u} : Prop := forAllGaussFieldSettings.{u} kummerImageIndexBoundAt
def KummerDualGeneratorsOfIndexBound.{u} : Prop := forAllGaussFieldSettings.{u} KummerDualGeneratorsOfIndexBoundAt
def minpolyCoeffTowerLevel.{u} : Prop := forAllGaussFieldSettings.{u} minpolyCoeffTowerLevelAt
def componentMapExists.{u} : Prop := forAllGaussFieldSettings.{u} componentMapExistsAt

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
