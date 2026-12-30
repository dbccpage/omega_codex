import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyConditions
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.CompatibleDegree
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Degree
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main
import Gln.AnabelianGeometry.Foundations.Assembly.WeakChebotarevDischarged.Main
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Main
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Main

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace HR

open B

section CurveRealizationSteps

variable (p l n g : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))

def FrG : Prop :=
  ∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧
    ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L A)
      (S : Fin n → HPlace (kF (K := K) p) L), IsHyperbolicCurveData (kF (K := K) p) L A g S ∧
    ∃ al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker, IsInertiaMarking π.ker c l S al ∧
    ∃ ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S),
      twFrob (p ^ d) ph ∧ KeepsS l S ph ∧ ∃ e : E, HE.Fr p (π e) u d ∧ MarkingIntertwinesConj π.ker l S ph al e

def AllGeneraHypotheses (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K] (S₀ : Set (ValuationSubring K)) : Prop :=
  p.Prime ∧ l.Prime ∧ p ≠ l ∧ B.IsFunField ka K ∧ Continuous π ∧ Function.Surjective π ∧
  S₀.Finite ∧ InertiaInnerOutside π S₀ ∧ (∀ u ∈ PL, HE.below u ∉ S₀) ∧ IsDensePlaceSet p PL ∧ FrG p l n g π c PL

def CurveRealizationConclusion : Prop :=
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A)
    (S : Fin n → HPlace (HE.Cl K) L), IsHyperbolicCurveData (HE.Cl K) L A g S ∧
  ∃ al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker, IsInertiaMarking π.ker c l S al ∧
  ∃ mA : HE.GK K → L ≃+* L,
    (∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧
    (∀ g₁ (x : HE.Cl K), mA g₁ (algebraMap _ L x) = algebraMap _ L (g₁ x)) ∧
    (∀ x : L, IsOpen {g₁ : HE.GK K | mA g₁ x = x}) ∧
    (∀ g₁ i, (S i).1.comap (mA g₁).symm.toRingHom = (S i).1) ∧
    ∀ (g₁ : HE.GK K) (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
      ∃ e : E, π e = g₁ ∧ MarkingIntertwinesConj π.ker l S gh al e

def IsCompatibleLift {k₁ L₁ A₁ : Type} [Field k₁] [Field L₁] [Algebra k₁ L₁] [Field A₁] [Algebra L₁ A₁]
    (S₁ : Fin n → HPlace k₁ L₁) (al : towerGaloisGroup₂ k₁ L₁ A₁ l (Set.range S₁) ≃ₜ* π.ker) (g₁ : HE.GK K) (gt : k₁ ≃+* k₁)
    (gh : twT k₁ L₁ A₁ l (Set.range S₁) ≃+* twT k₁ L₁ A₁ l (Set.range S₁)) : Prop :=
  (∀ x : L₁, ∃ y : L₁, gh (algebraMap L₁ _ x) = algebraMap L₁ _ y) ∧
  (∀ x : L₁, ∃ y : L₁, gh.symm (algebraMap L₁ _ x) = algebraMap L₁ _ y) ∧
  (∀ x : k₁, gh (algebraMap L₁ _ (algebraMap k₁ L₁ x)) = algebraMap L₁ _ (algebraMap k₁ L₁ (gt x))) ∧
  KeepsS l S₁ gh ∧ ∃ e : E, π e = g₁ ∧ MarkingIntertwinesConj π.ker l S₁ gh al e

def AllElementsConstant (D : HE.Datum K) : Prop := ∀ x : D.Om, x ∈ HE.algebraicConstants p D

def IsLinkedDatumAllGenera (D : HE.Datum K) : Prop :=
  (∃ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p),
    C.g = g ∧ IsCurveFamily p l n π c PL C Gla ze ∧
    ∀ s₀ ∈ PL, {v | ∃ s ∈ PL, HE.below s = v ∧ ∃ φ : C.L s ≃+* C.L s₀,
        (∀ x : kF (K := K) p, ∃ y : kF (K := K) p, φ (algebraMap _ _ x) = algebraMap _ _ y) ∧
        (∀ y : kF (K := K) p, ∃ x : kF (K := K) p, φ.symm (algebraMap _ _ y) = algebraMap _ _ x) ∧
        ∀ i, (C.S s₀ i).1 = (C.S s i).1.comap φ.symm.toRingHom}.Infinite → AllElementsConstant p D) ∧
  Countable (AlgebraicClosure D.Om) ∧
  (∃ T : Finset (AlgebraicClosure D.Om), ∀ x : AlgebraicClosure D.Om, ∃ P : Polynomial (AlgebraicClosure D.Om),
    P ≠ 0 ∧ (∀ j, P.coeff j ∈ Subfield.closure (T : Set (AlgebraicClosure D.Om))) ∧ P.eval x = 0) ∧
  ∃ (L₁ A₁ : Type) (_ : Field L₁) (_ : Field A₁) (_ : Algebra (AlgebraicClosure D.Om) L₁) (_ : Algebra L₁ A₁)
    (S₁ : Fin n → HPlace (AlgebraicClosure D.Om) L₁), IsHyperbolicCurveData (AlgebraicClosure D.Om) L₁ A₁ g S₁ ∧
  ∃ al : towerGaloisGroup₂ (AlgebraicClosure D.Om) L₁ A₁ l (Set.range S₁) ≃ₜ* π.ker, IsInertiaMarking π.ker c l S₁ al ∧
  (∀ (g₁ : HE.GK K) (gt : AlgebraicClosure D.Om ≃+* AlgebraicClosure D.Om),
    (∀ x : D.Om, gt (algebraMap _ _ x) = algebraMap _ _ (g₁ • x)) → ∃ gh, IsCompatibleLift l n π S₁ al g₁ gt gh) ∧
  ∃ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) ∧ ∃ Z : Finset L₁,
    IntermediateField.adjoin (AlgebraicClosure D.Om) (Z : Set L₁) = ⊤ ∧
    ∀ g₁ ∈ H, ∀ gt : AlgebraicClosure D.Om ≃+* AlgebraicClosure D.Om,
      (∀ x : D.Om, gt (algebraMap _ _ x) = algebraMap _ _ (g₁ • x)) →
      ∃ gh, IsCompatibleLift l n π S₁ al g₁ gt gh ∧ ∀ z ∈ Z, gh (algebraMap L₁ _ z) = algebraMap L₁ _ z

end CurveRealizationSteps

def ExistsLinkedDatumAffine : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ → 1 ≤ n →
    ∃ D : HE.Datum K, D.PL = PL ∧ HE.OmAx l D ∧ HE.EvAx p D ∧ IsLinkedDatumAllGenera p l n g π c PL D ∧
      (AllElementsConstant p D ∨ (HE.FirstRootCondition p l D ∧ HE.Rii p l D))

def AlgebraicCaseAllGenera : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ →
    ∀ D : HE.Datum K, D.PL = PL → HE.OmAx l D → HE.EvAx p D → IsLinkedDatumAllGenera p l n g π c PL D → AllElementsConstant p D → HE.HasStableValuationRing D

def AlgebraicOfDegreeCondition : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ →
    ∀ D : HE.Datum K, D.PL = PL → HE.DensityEvaluationRootConditions p l D → IsLinkedDatumAllGenera p l n g π c PL D →
      (∃ io ch, HE.EmbeddingWithCharacters p l D io ch) → CompatibleCharacterDegree p l D → AllElementsConstant p D

def F4G : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ →
    ∀ D : HE.Datum K, D.PL = PL → HE.OmAx l D → HE.EvAx p D → IsLinkedDatumAllGenera p l n g π c PL D → HE.HasStableValuationRing D →
      CurveRealizationConclusion l n g π c

theorem lawGCore_of_existsLinkedDatumAffine (hN : LocalFieldExtensionStatement) (hH : UnramifiedRankTwoRepExists) (h0 : FiniteFieldElementStatement) (hF : ExistsLinkedDatumAffine) (hA : AlgebraicCaseAllGenera) (h3 : AlgebraicOfDegreeCondition)
    (h4 : F4G) : LawGCore := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hs c S₀ hS hI PL hPL hD hFr
  have hy : AllGeneraHypotheses p l n g π c PL ka S₀ := ⟨hp, hl, hpl, hK, hπ, hs, hS, hI, hPL, hD, hFr⟩
  obtain ⟨D, hDP, hO, hE, hL, hX⟩ := hF p l n g ka K E π c S₀ PL hy hn
  have hPl : HE.HasStableValuationRing D := by
    rcases hX with hAlg | ⟨hRi, hRii⟩
    · exact hA p l n g ka K E π c S₀ PL hy D hDP hO hE hL hAlg
    · have hR : HE.DensityEvaluationRootConditions p l D := ⟨(den_iff_isDensePlaceSet p D).2 (hDP ▸ hD), hO, hE, hRi, hRii⟩
      have hK0 := exists_kummerCharacters_of_hypotheses hR (kummerCharacterHypotheses_of_isFunField p l hp hl hpl ka K hK D hR)
      rcases compatibleDegreeReconstruction_of_degreeUpgrades PadicSections.e0 degreeUpgradesToCompatible_holds FunctionFieldChebotarev.weak_chebotarev_holds hN hH h0 p l hp hl hpl ka K hK D hR with h | h
      · exact h
      · exact hA p l n g ka K E π c S₀ PL hy D hDP hO hE hL (h3 p l n g ka K E π c S₀ PL hy D hDP hR hL hK0 h)
  exact h4 p l n g ka K E π c S₀ PL hy D hDP hO hE hL hPl

theorem allGeneraRealization_of_parts (hW : WeilSchmidtFrobenius) (hU : UnitRootPart) (hN : LocalFieldExtensionStatement) (hH : UnramifiedRankTwoRepExists) (h0 : FiniteFieldElementStatement)
    (hF : WeilSchmidtFrobenius → UnitRootPart → GreenBrauerCharacters.Green → ExistsLinkedDatumAffine) (hA : AlgebraicCaseAllGenera) (h3 : AlgebraicOfDegreeCondition) (h4 : F4G) : LawGCore :=
  lawGCore_of_existsLinkedDatumAffine hN hH h0 (hF hW hU GreenBrauerCharacters.Green_holds) hA h3 h4

end HR
end G
end PadicSections
