import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.CyclicTowerValuations AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFields.TorsorsToCurve AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

def AxFixedFieldsTwistedInvariantsAtEveryPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (A : GaussFieldArithmeticForm S)
    (res : isometricAutFixing A.H →* A.U), 2 ≤ p → IsRes A res →
    (∀ c : CC, (∀ τ : isometricAutFixing S.FF, τ.1 c = c) → c ∈ S.FF) ∧
    (∀ c : CC, (∀ σ : isometricAutFixing A.H, σ.1 c = c) → c ∈ A.H) ∧
    ∀ V : Subgroup (padicInertiaSubgroup p), IsOpen (V : Set (padicInertiaSubgroup p)) →
      (∀ (m : ℤ) (c : CC), m ≠ 0 → (∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V →
        S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) ^ m : ℤ_[p]ˣ) : ℤ_[p]) * σ.1 c = c) → c = 0) ∧
      ∀ (l : padicInertiaSubgroup p → ℤ_[p]) (c : CC), ContinuousOn l V →
        (∀ u ∈ V, ∀ u' ∈ V, l (u * u') = l u + l u') →
        (∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V → σ.1 c - c = S.zp (l (res σ))) →
        ∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V → l (res σ) = 0

def DescentTheoremAtEveryPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (A : GaussFieldArithmeticForm S)
    (res : isometricAutFixing A.H →* A.U) (ε : ℕ → CC) (D : Fin S.g → CC → CC) (h : ℕ) (ρ : Rep A.U h)
    (P : isometricAutFixing A.H → Fin h → ℤ_[p]), 2 ≤ p → IsRes A res → isCompatibleRootsOfUnity p ε → isLogDerivations S D →
    Coc A res ρ P →
    (∀ i, Hom S.FF (geometricComponent A P i)) ∧
    (∀ (σ : isometricAutFixing A.H) (i : Fin h) (k : Fin S.g),
      ∑ i', S.zp (ρ (res σ) (Pi.single i' 1) i) * σ.1 (eta S ε D (geometricComponent A P i') k) =
        S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) * eta S ε D (geometricComponent A P i) k) ∧
    (∀ w : Fin h → ℂ_[p], LinearFormHasWeight ρ 1 w → ∀ k, weightedEtaCoeff A ε D P w k ∈ A.H) ∧
    ∀ (m : ℤ) (w : Fin h → ℂ_[p]), m ≠ 1 → LinearFormHasWeight ρ m w → ∀ k, weightedEtaCoeff A ε D P w k = 0

def EigenvectorSumsEqKernelAtEveryPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (A : GaussFieldArithmeticForm S)
    (res : isometricAutFixing A.H →* A.U) (ε : ℕ → CC) (D : Fin S.g → CC → CC) (h : ℕ) (ρ : Rep A.U h)
    (P : isometricAutFixing A.H → Fin h → ℤ_[p]), 2 ≤ p → IsRes A res → isCompatibleRootsOfUnity p ε → isLogDerivations S D →
    (∀ a : Fin h → ℤ_[p], Continuous fun u : A.U => ρ u a) → Clean ρ → Coc A res ρ P →
    ((∀ i k, eta S ε D (geometricComponent A P i) k = 0) → ∀ τ : isometricAutFixing S.FF, P (inc A τ) = 0) ∧
    ∀ (n e : ℕ) (w : Fin n → Fin h → ℂ_[p]) (up : Fin e → Fin h → ℂ_[p]),
      (∀ a, LinearFormHasWeight ρ 1 (w a)) → (∀ l, LinearFormHasWeight ρ 0 (up l)) →
      (∀ v : Fin h → ℂ_[p], (∀ a, ∑ i, w a i * v i = 0) → (∀ l, ∑ i, up l i * v i = 0) →
        v = 0) →
      (∀ a k, weightedEtaCoeff A ε D P (w a) k = 0) → ∀ τ : isometricAutFixing S.FF, P (inc A τ) = 0

end AbsoluteGrothendieck.GaussFieldAbelConverse

end
