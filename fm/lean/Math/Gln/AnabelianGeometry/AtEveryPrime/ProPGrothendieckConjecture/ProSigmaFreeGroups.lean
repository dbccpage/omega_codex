import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.FreeGroupTowers


noncomputable section

namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField Polynomial ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)
variable (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k Q F : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (r : ℕ)

def IsFreeProSigmaOfRankAtEveryPrime : Prop := 2 ≤ p ∧ p ∈ P ∧ (∃ a : Fin r → Q, FeS P a) ∧ ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P

def FreeLevelProPQuotientsAtEveryPrime : Prop := IsFreeProSigmaOfRankAtEveryPrime p P Q r → ∀ (V : Subgroup Q) (q : V →* F), IsOpen (V : Set Q) → V.Normal → ProfiniteSurfaceGroupLocal.Up p V q → IsFreeProPOfRankAtLeastTwoAtEveryPrime p F (rk V r) ∧
  ∀ s : Q, (∀ u u' : V, (u' : Q) = s * u * s⁻¹ → q u' = q u) → s ∈ V

def ProSigmaFreeQuotientCuspsAtEveryPrime : Prop := IsFreeProSigmaOfRankAtEveryPrime p P Q r → ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
  [IsAlgClosed (algebraicClosure K Ω)] (L : IntermediateField K Ω) C (h : Ge L →* Q), Cv L C → Continuous h → Function.Surjective h → NuS L C P ≤ h.ker →
  Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, Rep L h T e → ((∃ D : Set (ValuationSubring L), D.Finite ∧ h.ker = NuS L D P) → Max T r) ∧
    ((h.ker.map (Ge L).subtype).Normal → Max T r → ∃ D : Set (ValuationSubring L), D.Finite ∧ h.ker = NuS L D P)

end ProPGrothendieck.ProSigmaFreeGroups
