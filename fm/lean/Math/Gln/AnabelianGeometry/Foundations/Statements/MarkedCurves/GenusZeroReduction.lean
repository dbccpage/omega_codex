import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions
import Gln.AnabelianGeometry.Foundations.Assembly.WeakChebotarevDischarged.Main
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.CompatibleDegree
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Degree
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main

noncomputable section

namespace PadicSections
namespace G
namespace HR

section Seams

variable (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))

def FrH : Prop :=
  ∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ a : Fin n → Option (kF (K := K) p), PtNorm a ∧
    (∀ i, Option.map (fun x => x ^ (p ^ d)) (a i) = a i) ∧
    ∃ al : MarkedLineGaloisGroup l a ≃ₜ* π.ker, Mark π.ker c l a al ∧
    ∃ ph : MarkedLineTower l a ≃+* MarkedLineTower l a, FixesLineCoordinate l a ph ∧ ActsAsPowOnConstants l a (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ Rel π.ker l a ph al e

def GenusZeroReconstructionConclusion : Prop :=
  ∃ a : Fin n → Option (HE.Cl K), PtNorm a ∧ (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) ∧
    ∃ al : MarkedLineGaloisGroup l a ≃ₜ* π.ker, Mark π.ker c l a al ∧
      ∀ (g : HE.GK K) (gh : MarkedLineTower l a ≃+* MarkedLineTower l a), FixesLineCoordinate l a gh →
        (∀ x : HE.Cl K, gh (cM l a x) = cM l a (g x)) →
        ∃ e : E, π e = g ∧ Rel π.ker l a gh al e


def Hyps (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K] (S : Set (ValuationSubring K)) : Prop :=
  p.Prime ∧ l.Prime ∧ p ≠ l ∧ 3 ≤ n ∧ B.IsFunField ka K ∧ Continuous π ∧ Function.Surjective π ∧
  S.Finite ∧ InertiaInnerOutside π S ∧ (∀ u ∈ PL, HE.below u ∉ S) ∧ IsDensePlaceSet p PL ∧ FrH p l n π c PL

def frattiniSeries (F : Subgroup E) : ℕ → Subgroup E
  | 0 => F
  | m + 1 => (Subgroup.closure ({y | ∃ x ∈ frattiniSeries F m, y = x ^ l} ∪
      {y | ∃ x ∈ frattiniSeries F m, ∃ z ∈ frattiniSeries F m, y = x * z * x⁻¹ * z⁻¹})).topologicalClosure

def aStar {D : HE.Datum K} (t : Fin n → Option D.Om) : Fin n → Option (AlgebraicClosure D.Om) :=
  fun i => Option.map (algebraMap D.Om (AlgebraicClosure D.Om)) (t i)

def Link (D : HE.Datum K) : Prop :=
  ∃ (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p)) (t : Fin n → Option D.Om) (i0 : ℕ),
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ PtNorm (aU u) ∧
    (∀ i, Option.map (fun x => x ^ (p ^ d)) (aU u i) = aU u i) ∧
    ∃ al : MarkedLineGaloisGroup l (aU u) ≃ₜ* π.ker, Mark π.ker c l (aU u) al ∧
    ∃ ph : MarkedLineTower l (aU u) ≃+* MarkedLineTower l (aU u), FixesLineCoordinate l (aU u) ph ∧ ActsAsPowOnConstants l (aU u) (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ Rel π.ker l (aU u) ph al e) ∧
  PtNorm t ∧ (∀ (g : HE.GK K) i, Option.map (fun x => g • x) (t i) = t i) ∧
  (∀ i, (∀ x ∈ t i, x ∈ D.R i0) ∧
    HE.AA D fun u => Option.map (D.ev i0 u) (t i) = Option.map Subtype.val (aU u i)) ∧
  (∀ x : D.Om, ∃ P : Polynomial D.Om, P ≠ 0 ∧
    (∀ j, P.coeff j ∈ Subfield.closure {y | ∃ i, y ∈ t i}) ∧ P.eval x = 0) ∧
  ∃ al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker, Mark π.ker c l (aStar n t) al ∧
    ∀ (g : HE.GK K) (gh : MarkedLineTower l (aStar n t) ≃+* MarkedLineTower l (aStar n t)), FixesLineCoordinate l (aStar n t) gh →
      (∀ y : AlgebraicClosure D.Om, ∃ y', gh (cM l (aStar n t) y) = cM l (aStar n t) y') →
      (∀ x : D.Om, gh (cM l (aStar n t) (algebraMap D.Om _ x)) = cM l (aStar n t) (algebraMap D.Om _ (g • x))) →
      ∃ e : E, π e = g ∧ Rel π.ker l (aStar n t) gh al e

end Seams

def ExistsLinkedDatumGenusZero : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∃ D : HE.Datum K, D.PL = PL ∧ HE.DensityEvaluationRootConditions p l D ∧ Link p l n π c PL D

def F3R : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ D : HE.Datum K, D.PL = PL → HE.DensityEvaluationRootConditions p l D → Link p l n π c PL D →
      (∃ io ch, HE.EmbeddingWithCharacters p l D io ch) → CompatibleCharacterDegree p l D → HE.HasStableValuationRing D

def F4R : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ D : HE.Datum K, D.PL = PL → HE.DensityEvaluationRootConditions p l D → Link p l n π c PL D → HE.HasStableValuationRing D → GenusZeroReconstructionConclusion l n π c

theorem law0Core_of_existsLinkedDatumGenusZero (hC : WeakChebotarevFunctionField) (hN : LocalFieldExtensionStatement) (hH : UnramifiedRankTwoRepExists) (h0 : FiniteFieldElementStatement) (hF : ExistsLinkedDatumGenusZero) (h3 : F3R)
    (h4 : F4R) : Law0Core := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hs c S hS hI PL hPL hD hFr
  have hy : Hyps p l n π c PL ka S := ⟨hp, hl, hpl, hn, hK, hπ, hs, hS, hI, hPL, hD, hFr⟩
  obtain ⟨D, hDP, hR, hL⟩ := hF p l n ka K E π c S PL hy
  have hK0 := exists_kummerCharacters_of_hypotheses hR (kummerCharacterHypotheses_of_isFunField p l hp hl hpl ka K hK D hR)
  have hPD : HE.HasStableValuationRing D := by
    rcases compatibleDegreeReconstruction_of_degreeUpgrades PadicSections.e0 degreeUpgradesToCompatible_holds hC hN hH h0 p l hp hl hpl ka K hK D hR with h | h
    · exact h
    · exact h3 p l n ka K E π c S PL hy D hDP hR hL hK0 h
  exact h4 p l n ka K E π c S PL hy D hDP hR hL hPD


def GenusZeroRealization : Prop := WeilSchmidtFrobenius → UnitRootPart → GreenBrauerCharacters.Green → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement → Law0Core

theorem genusZeroRealization_of_parts (hF : WeilSchmidtFrobenius → UnitRootPart → GreenBrauerCharacters.Green → ExistsLinkedDatumGenusZero) (h3 : F3R) (h4 : F4R) : GenusZeroRealization :=
  fun hW hU hG hC hN hH h0 => law0Core_of_existsLinkedDatumGenusZero hC hN hH h0 (hF hW hU hG) h3 h4

end HR
end G
end PadicSections
