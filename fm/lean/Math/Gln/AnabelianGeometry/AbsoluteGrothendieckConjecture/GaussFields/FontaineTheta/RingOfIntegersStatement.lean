import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.Statement

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

def tiltPthRoot {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
    (ε : PreTilt R p) : PreTilt R p :=
  (_root_.frobeniusEquiv (PreTilt R p) p).symm ε

def af1_omega {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
    (ε : PreTilt R p) : WittVector p (PreTilt R p) :=
  ∑ i ∈ Finset.range p, teichmuller p (tiltPthRoot p ε) ^ i

section OC

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]

def ultrametricClosedUnitBallSubring : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

variable [CompleteSpace K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime]

def unitBallRingProperties : Prop :=
  0 < ‖(p : K)‖ → ‖(p : K)‖ < 1 →
  (¬IsUnit (p : ultrametricClosedUnitBallSubring K) ∧ IsAdicComplete (span {(p : ultrametricClosedUnitBallSubring K)}) (ultrametricClosedUnitBallSubring K)) ∧
  ∀ [Fact ¬IsUnit (p : ultrametricClosedUnitBallSubring K)] [IsAdicComplete (span {(p : ultrametricClosedUnitBallSubring K)}) (ultrametricClosedUnitBallSubring K)],
    (af1_NoPTorsion (ultrametricClosedUnitBallSubring K) p ∧ isSemiperfectModP (ultrametricClosedUnitBallSubring K) p ∧
      IsDomain (PreTilt (ultrametricClosedUnitBallSubring K) p)) ∧
    (∃ ε : PreTilt (ultrametricClosedUnitBallSubring K) p, ε.untilt = 1 ∧ (tiltPthRoot p ε).untilt ≠ 1) ∧
    ∀ ε : PreTilt (ultrametricClosedUnitBallSubring K) p, ε.untilt = 1 → (tiltPthRoot p ε).untilt ≠ 1 →
      (tiltPthRoot p ε).untilt - 1 ∈ nonZeroDivisors (ultrametricClosedUnitBallSubring K) ∧
      (af1_omega p ε).coeff 0 ∈ nonZeroDivisors (PreTilt (ultrametricClosedUnitBallSubring K) p) ∧
      (∀ x : PreTilt (ultrametricClosedUnitBallSubring K) p, PreTilt.coeff 0 x = 0 → ∃ y, x = (af1_omega p ε).coeff 0 * y) ∧
      af1_IsKerGen (ultrametricClosedUnitBallSubring K) p (af1_omega p ε) ∧
      RingHom.ker (fontaineTheta (ultrametricClosedUnitBallSubring K) p) = span {af1_omega p ε} ∧
      teichmuller p ε - 1 = af1_omega p ε * (teichmuller p (tiltPthRoot p ε) - 1)

end OC

end

end AbsoluteGrothendieck.GaussFields.H1
