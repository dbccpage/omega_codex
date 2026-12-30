import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.ProSigmaSurfaceGroups
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.ProSigmaFreeGroups
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)

section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]

structure ProPLevelAtEveryPrime (J : Set Q) where
  O : OpenNormalSubgroup Q
  Y : ClosedProPSurfaceGroupAtEveryPrime p
  q : O.toSubgroup →* Y.Q
  con : Continuous q
  sur : Function.Surjective q
  ker : q.ker = primeSetResidualKernel {p} (Subtype.val ⁻¹' J)
variable {p} {J : Set Q} (l : ProPLevelAtEveryPrime p J) {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

variable (p) in
def TowerHasGroupTypeAtEveryPrime (P : Set ℕ) (T : BranchedGaloisCover k Q) : Prop := (∃ (g : ℕ) (a b : Fin g → Q), ProSigmaSurfaceGroups.IsProSigmaSurfaceGroupAtEveryPrime p P a b ∧ T.IsFreeOnPlacesWithGenus g) ∨ ∃ r, ProSigmaFreeGroups.IsFreeProSigmaOfRankAtEveryPrime p P Q r ∧ FreeGroupTowers.Max T r

end

def ForAllFieldsAndGroupsAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q],
    2 ≤ p → Nonempty (k →+* Qb p) → T p k Q

def EqualGenusEqualRamificationAtEveryPrime : Prop := ForAllFieldsAndGroupsAtEveryPrime fun _ _ k Q _ _ _ _ _ _ => ∀ (k₀ L : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] [Field L] [Algebra k L] (T : BranchedGaloisCover k₀ Q) (af : Q →* RingAut L), ProfiniteSurfaceGroupLocal.Lin k af → Function.Injective af →
  (∀ (U : OpenSubgroup Q) n, IsFunctionFieldOfGenus k₀ (fx k₀ T.af U) n → IsFunctionFieldOfGenus k (fx k af U) n) → (∀ S₀, IsRamifiedOnlyOver (k := k₀) T.af S₀ → ∃ S, S.card = S₀.card ∧ IsRamifiedOnlyOver (k := k) af S) ∧ PlaceStabilizers k af = PlaceStabilizers k₀ T.af

def TowerOfCurveHasGroupTypeAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (M : IntermediateField K Ω) C (h : Ge M →* Q), 2 ≤ p → p ∈ P → Nonempty (algebraicClosure K Ω →+* Qb p) → Cv M C → Continuous h → Function.Surjective h → NuS M C P ≤ h.ker →
  ∀ T e, Rep M h T e → (∀ 𝓘, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M C h → TowerHasGroupTypeAtEveryPrime p P T ∧ 𝓘 = PlaceStabilizers (algebraicClosure K Ω) T.af) ∧
    ((h.ker.map (Ge M).subtype).Normal → TowerHasGroupTypeAtEveryPrime p P T → ∃ D, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P (PlaceStabilizers (algebraicClosure K Ω) T.af) M D h)

end ProPGrothendieck.TowerLevels₃
