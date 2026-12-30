import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupStatement
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Tower


noncomputable section

namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k Q F : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ}

variable {Q} in
def IsProSigmaSurfaceGroupAtEveryPrime (a b : Fin g → Q) : Prop := 2 ≤ p ∧ p ∈ P ∧ SfS P a b ∧ ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P
variable (a b : Fin g → Q)

def SurfaceLevelProPQuotientsAtEveryPrime : Prop := IsProSigmaSurfaceGroupAtEveryPrime p P a b → ∀ (V : Subgroup Q) (q : V →* F), IsOpen (V : Set Q) → V.Normal → ProfiniteSurfaceGroupLocal.Up p V q →
  (∀ s : Q, (∀ u u' : V, (u' : Q) = s * u * s⁻¹ → q u' = q u) → s ∈ V) ∧ ∃ α β : Fin (V.index * (g - 1) + 1) → (⊤ : Subgroup F), IsProPSurfaceGroupAtEveryPrime p α β ∧
    ∀ (ψ : MulAut Q) (κ : MulAut F) u, Continuous ψ → (∀ v : V, ∃ v' : V, (v' : Q) = ψ v ∧ q v' = κ (q v)) → (ActsOnSecondHomologyBy p (tp a) (tp b) ψ u ↔ ActsOnSecondHomologyBy p α β κ u)
variable (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]

def B1AtEveryPrime : Prop := ForallProSigmaSurfaceQuotientsAtEveryPrime fun p _ P K Ω Q _ _ _ L _ _ g a b h => CompactSpace Q ∧ TotallyDisconnectedSpace Q ∧ IsProSigmaSurfaceGroupAtEveryPrime p P a b ∧
  ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)], (∃ T e, Rep L h T e) ∧
    (Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, Rep L h T e → (T.IsFreeOnPlacesWithGenus g ↔ h.ker = NuS L ∅ P))

end ProPGrothendieck.ProSigmaSurfaceGroups
