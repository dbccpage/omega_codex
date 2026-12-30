import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CommutatorCochainStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.ScalarCommutators.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.OneFormCoordinates.Statement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.OneFormCoordinates AbsoluteGrothendieck.GaussFields.ScalarCommutators

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

def kummerDerivationHypotheses (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) : Prop :=
  isKummerData S ε r κ ∧ isLogDerivations S D ∧
  (∀ j, ∀ a ∈ S.FF, ‖S.de ^ 3 * D j a‖ ≤ ‖a‖) ∧
  (∀ j l, ∀ a ∈ S.FF, D j (D l a) = D l (D j a)) ∧
  S.de ≠ 0 ∧ IsClosed (S.FF : Set CC) ∧
  hasComponentMap S ∧
  (∀ ε' r' κ', isKummerData S ε' r' κ' → axLemmaTowerLimit S r' κ' ∧ hasAlmostSurjectiveTrace S κ') ∧
  axLemmaBaseField S ∧ kummerLogDerivCoboundaryAt S

def isKummerApproxData (S : gaussFieldSetting p CC) (ε : ℕ → CC) {h : ℕ} (P : Fin h → isometricAutFixing S.FF → ℤ_[p])
    (f : Fin h → ℕ → CC) (rf : Fin h → ℕ → ℕ → CC) (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p])
    (w : Fin S.g → Fin h → CC) : Prop :=
  (∀ i k, f i k ∈ S.FF ∧ f i k ≠ 0 ∧ isCompatiblePowRoots p (f i k) (rf i k) ∧
    isKummerMap S.FF ε (rf i k) (ka i k) ∧
    ∀ σ, PadicInt.toZModPow k (P i σ) = PadicInt.toZModPow k (ka i k σ)) ∧
  ∀ a i, w a i ∈ S.C' ∧ ‖w a i‖ ≤ 1

def logDerivApproximant {g h : ℕ} (D : Fin g → CC → CC) (f : Fin h → ℕ → CC) (i : Fin h) (k : ℕ)
    (j : Fin g) : CC :=
  D j (f i k) / f i k

def gaussLinearCombination (S : gaussFieldSetting p CC) {h : ℕ} (w : Fin S.g → Fin h → CC) (i : Fin h) : CC :=
  ∑ a, S.y a * w a i

def isLogDerivLimit {g h : ℕ} (D : Fin g → CC → CC) (f : Fin h → ℕ → CC) (la : Fin h → Fin g → CC) :
    Prop :=
  ∀ i j, Filter.Tendsto (fun k => logDerivApproximant D f i k j) Filter.atTop (nhds (la i j))

def linearCombinationApproxCoboundary (S : gaussFieldSetting p CC) {h : ℕ} (P : Fin h → isometricAutFixing S.FF → ℤ_[p])
    (w : Fin S.g → Fin h → CC) : Prop :=
  ∀ k : ℕ, ∃ x' : CC, ∀ σ : isometricAutFixing S.FF,
    ‖∑ i, gaussLinearCombination S w i * S.zp (P i σ) - (σ.1 x' - x')‖ ≤ (p : ℝ) ^ (-(k : ℝ))

def cupCochainModPow (S : gaussFieldSetting p CC) {h : ℕ} (k : ℕ) (ψ : Fin h → Fin h → ℤ_[p])
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (σ τ : isometricAutFixing S.FF) : ZMod (p ^ k) :=
  ∑ i, ∑ l, if l < i then PadicInt.toZModPow k (ψ i l) * PadicInt.toZModPow k (P i σ) *
    PadicInt.toZModPow k (P l τ) else 0

def cupIsCoboundaryModPow (S : gaussFieldSetting p CC) {h : ℕ} (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (m : ℕ)
    (ψ : Fin h → Fin h → ℤ_[p]) : Prop :=
  ∀ k : ℕ, ∃ n : isometricAutFixing S.FF → ZMod (p ^ k), factorsThroughFiniteQuotient S.FF n ∧
    ∀ σ τ : isometricAutFixing S.FF, n τ - n (σ * τ) + n σ = (m : ZMod (p ^ k)) * cupCochainModPow S k ψ P σ τ

def elementaryPadicMatrix {h : ℕ} (i0 l0 : Fin h) : Fin h → Fin h → ℤ_[p] :=
  fun i l => if i = i0 ∧ l = l0 then 1 else 0

def closedFormVanishingWedge (S : gaussFieldSetting p CC) (D : Fin S.g → CC → CC) {h : ℕ}
    (w : Fin S.g → Fin h → CC) (la : Fin h → Fin S.g → CC) (d : ℕ) (hg : S.g = d + 1) : Prop :=
  ∃ (D' : Fin (d + 1) → Derivation ℤ S.FF S.FF) (θ : Fin (d + 1) → S.FF)
    (E : Fin (d + 1) → Fin (d + 1) → S.FF),
    (∀ k (a : S.FF), ((D' k a : S.FF) : CC) = (S.y (Fin.cast hg.symm k))⁻¹ *
      D (Fin.cast hg.symm k) a) ∧
    (∀ j, (θ j : CC) = S.y (Fin.cast hg.symm j)) ∧
    (∀ a k, (E a k : CC) =
      (∑ i, w (Fin.cast hg.symm a) i * la i (Fin.cast hg.symm k)) / S.y (Fin.cast hg.symm k)) ∧
    (∀ j k, D' k (θ j) = if j = k then 1 else 0) ∧
    (∀ a k l, D' l (E a k) = D' k (E a l)) ∧
    (∀ k, ∑ a, θ a * E a k = 0) ∧
    (∀ a b k l, E a k * E b l = E a l * E b k) ∧
    ((∀ a k, E a k = 0) ∨ closedFormMatrixHypotheses D' θ E) ∧
    ((∃ a k, E a k ≠ 0) → ∃ (ρ : S.FF) (yv : Fin (d + 1) → S.FF), rankOneFormConclusion D' θ E ρ yv)

def logDerivLimitExistsAt (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) {h : ℕ}
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC) (rf : Fin h → ℕ → ℕ → CC)
    (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p]) (w : Fin S.g → Fin h → CC) : Prop :=
  kummerDerivationHypotheses S ε r κ D → isKummerApproxData S ε P f rf ka w →
    ∃ la : Fin h → Fin S.g → CC, (∀ i j, la i j ∈ S.FF) ∧ isLogDerivLimit D f la

def logDerivLimitClosedAt (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) {h : ℕ}
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC) (rf : Fin h → ℕ → ℕ → CC)
    (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p]) (w : Fin S.g → Fin h → CC) : Prop :=
  kummerDerivationHypotheses S ε r κ D → isKummerApproxData S ε P f rf ka w →
    ∀ la, isLogDerivLimit D f la → ∀ i j l, D l (la i j) = D j (la i l)

def logDerivLimitLinearRelationAt (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) {h : ℕ}
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC) (rf : Fin h → ℕ → ℕ → CC)
    (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p]) (w : Fin S.g → Fin h → CC) : Prop :=
  kummerDerivationHypotheses S ε r κ D → isKummerApproxData S ε P f rf ka w →
    ∀ la, isLogDerivLimit D f la → linearCombinationApproxCoboundary S P w → ∀ j, ∑ i, gaussLinearCombination S w i * la i j = 0

def logDerivLimitWedgeRelationAt (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) {h : ℕ}
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC) (rf : Fin h → ℕ → ℕ → CC)
    (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p]) (w : Fin S.g → Fin h → CC) : Prop :=
  kummerDerivationHypotheses S ε r κ D → isKummerApproxData S ε P f rf ka w →
    ∀ la, isLogDerivLimit D f la → ∀ (m : ℕ), 1 ≤ m → ∀ ψ : Fin h → Fin h → ℤ_[p],
      cupIsCoboundaryModPow S P m ψ → ∀ j j',
        ∑ i, ∑ l, (if l < i then S.zp (ψ i l) * (la i j * la l j' - la i j' * la l j) else 0) = 0

def logDerivLimitClosedFormAt (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) {h : ℕ}
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC) (rf : Fin h → ℕ → ℕ → CC)
    (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p]) (w : Fin S.g → Fin h → CC) : Prop :=
  kummerDerivationHypotheses S ε r κ D → isKummerApproxData S ε P f rf ka w →
    ∀ la, isLogDerivLimit D f la → linearCombinationApproxCoboundary S P w → ∀ (m : ℕ), 1 ≤ m →
      (∀ i0 l0 : Fin h, l0 < i0 → cupIsCoboundaryModPow S P m (elementaryPadicMatrix i0 l0)) →
      ∀ (d : ℕ) (hg : S.g = d + 1), closedFormVanishingWedge S D w la d hg

def logDerivLimitTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (h : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC)
    (rf : Fin h → ℕ → ℕ → CC) (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p])
    (w : Fin S.g → Fin h → CC),
    kummerDerivationHypotheses S ε r κ D → isKummerApproxData S ε P f rf ka w →
      (∃ la : Fin h → Fin S.g → CC, (∀ i j, la i j ∈ S.FF) ∧ isLogDerivLimit D f la) ∧
      ∀ la : Fin h → Fin S.g → CC, isLogDerivLimit D f la →
        (∀ i j l, D l (la i j) = D j (la i l)) ∧
        (linearCombinationApproxCoboundary S P w → ∀ j, ∑ i, gaussLinearCombination S w i * la i j = 0) ∧
        (∀ (m : ℕ), 1 ≤ m → ∀ ψ : Fin h → Fin h → ℤ_[p], cupIsCoboundaryModPow S P m ψ → ∀ j j',
          ∑ i, ∑ l, (if l < i then S.zp (ψ i l) * (la i j * la l j' - la i j' * la l j)
            else 0) = 0) ∧
        (linearCombinationApproxCoboundary S P w → ∀ (m : ℕ), 1 ≤ m →
          (∀ i0 l0 : Fin h, l0 < i0 → cupIsCoboundaryModPow S P m (elementaryPadicMatrix i0 l0)) →
          ∀ (d : ℕ) (hg : S.g = d + 1), closedFormVanishingWedge S D w la d hg)

def logDerivLimitExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (h : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC)
    (rf : Fin h → ℕ → ℕ → CC) (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p])
    (w : Fin S.g → Fin h → CC), logDerivLimitExistsAt S ε r κ D P f rf ka w

def logDerivLimitClosed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (h : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC)
    (rf : Fin h → ℕ → ℕ → CC) (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p])
    (w : Fin S.g → Fin h → CC), logDerivLimitClosedAt S ε r κ D P f rf ka w

def logDerivLimitLinearRelation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (h : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC)
    (rf : Fin h → ℕ → ℕ → CC) (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p])
    (w : Fin S.g → Fin h → CC), logDerivLimitLinearRelationAt S ε r κ D P f rf ka w

def logDerivLimitWedgeRelation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (h : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC)
    (rf : Fin h → ℕ → ℕ → CC) (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p])
    (w : Fin S.g → Fin h → CC), logDerivLimitWedgeRelationAt S ε r κ D P f rf ka w

def logDerivLimitClosedForm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (h : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC)
    (rf : Fin h → ℕ → ℕ → CC) (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p])
    (w : Fin S.g → Fin h → CC), logDerivLimitClosedFormAt S ε r κ D P f rf ka w

def cupCoboundaryOfFiniteExtension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (h k m : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (ψ : Fin h → Fin h → ℤ_[p])
    (L M : Type) [Field L] [Algebra S.FF L] [FiniteDimensional S.FF L] [Algebra L CC]
    [AddCommGroup M] [Module L M] [Module.Finite L M]
    (π : isometricAutFixing S.FF →* (L ≃ₐ[S.FF] L)) (T : isometricAutFixing S.FF → M →+ M)
    (c : isometricAutFixing S.FF → isometricAutFixing S.FF → L),
    isCompatibleRootsOfUnity p ε →
    (∀ a : S.FF, algebraMap L CC (algebraMap S.FF L a) = a) →
    Function.Surjective π →
    (∀ (g : isometricAutFixing S.FF) (x : L), g.1 (algebraMap L CC x) = algebraMap L CC (π g x)) →
    Module.finrank L M = m →
    (∀ σ, Function.Bijective (T σ)) →
    (∀ σ τ, π σ = π τ → ∀ x : M, T σ x = T τ x) →
    (∀ σ (a : L) (x : M), T σ (a • x) = π σ a • T σ x) →
    (∀ σ τ (x : M), T σ (T τ x) = c σ τ • T (σ * τ) x) →
    (∀ σ τ, algebraMap L CC (c σ τ) = ε k ^ (cupCochainModPow S k ψ P σ τ).val) →
    ∃ n : isometricAutFixing S.FF → ZMod (p ^ k), factorsThroughFiniteQuotient S.FF n ∧
      ∀ σ τ, n τ - n (σ * τ) + n σ = (m : ZMod (p ^ k)) * cupCochainModPow S k ψ P σ τ

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
