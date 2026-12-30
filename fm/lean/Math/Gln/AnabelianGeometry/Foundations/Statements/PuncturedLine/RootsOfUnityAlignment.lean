import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.AllPlacesFirstStage

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def isMarkedProEllDatum {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (p l : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K))
    (d : ℕ) (b : Fin n → Option (HR.kF (K := K) p)) (al : HR.MarkedLineGaloisGroup l b ≃ₜ* π.ker) : Prop :=
  HE.DegIs p u d ∧ HR.PtNorm b ∧ (∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) ∧
  HR.Mark π.ker c l b al ∧ ∃ ph : HR.MarkedLineTower l b ≃+* HR.MarkedLineTower l b, HR.FixesLineCoordinate l b ph ∧ HR.ActsAsPowOnConstants l b (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ HR.Rel π.ker l b ph al e

def isAlignmentOfProEllData {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (p l : ℕ) (π : E →* HE.GK K) (b0 : Fin n → Option (HR.kF (K := K) p))
    (al0 : HR.MarkedLineGaloisGroup l b0 ≃ₜ* π.ker) (b : Fin n → Option (HR.kF (K := K) p)) (al : HR.MarkedLineGaloisGroup l b ≃ₜ* π.ker)
    (si : HR.kF (K := K) p ≃+* HR.kF (K := K) p) : Prop :=
  ∀ c : ℕ, ∀ i : Fin n, i.1 ≠ 2 → ∀ (f : π.ker) (y : HR.MarkedLineTower l b) (y0 : HR.MarkedLineTower l b0),
    y ^ (l ^ c) = HR.tM l b - HR.cM l b ((b i).getD 0) →
    y0 ^ (l ^ c) = HR.tM l b0 - HR.cM l b0 ((b0 i).getD 0) →
    ∀ ze ze0 : HR.kF (K := K) p, al.symm f y = HR.cM l b ze * y →
      al0.symm f y0 = HR.cM l b0 ze0 * y0 → ze0 = si ze

def ProEllDataPairwiseAligned : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S : Set (ValuationSubring K)), S.Finite → HR.InertiaInnerOutside π S →
  (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∃ d b al, isMarkedProEllDatum p l π c u d b al) →
  ∀ u0 ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∀ d0 b0 al0, isMarkedProEllDatum p l π c u0 d0 b0 al0 →
  ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∀ d b al, isMarkedProEllDatum p l π c u d b al →
    ∃ si, isAlignmentOfProEllData p l π b0 al0 b al si

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
