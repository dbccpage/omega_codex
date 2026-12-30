import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PrimeToPHomForm.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.FiniteFieldReduction

noncomputable section

namespace PadicSections
namespace G
namespace PrimeToPHomForm

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  {T : IntermediateField L A}

structure LayerFrameData {n : ℕ} (S : Fin n → HPlace (kF (K := K) p) L) (om : HE.GK K →* TowerAutomorphismGroup L0 T)
    (si : kF (K := K) p →+* kF (K := K) p) (g0 : T) (y0 : HE.Cl K)
    {Y : IntermediateField L A} (hY : Y ≤ T) (pt : T →+* HE.Cl K) (z : Y) (y : HE.Cl K) (M : Subfield (HE.Cl K))
    (Si : Finset (kF (K := K) p)) (H : Subgroup (HE.GK K)) : Prop where
  lay : Layer T Y
  g0Y : (g0 : A) ∈ Y
  pk : ∀ c, pt (constantsToIntermediateField (K := K) (p := p) T c) = (si c : HE.Cl K)
  py : pt g0 = y0
  gen : GenGe2 (p := p) (LayerImageSubfield hY pt)
  deg : (ConstantsAdjoinElement (K := K) (p := p) y).relfinrank (LayerImageSubfield hY pt) ≠ 0 ∧ ¬ p ∣ (ConstantsAdjoinElement (K := K) (p := p) y).relfinrank (LayerImageSubfield hY pt)
  CM : LayerImageSubfield hY pt ≤ M
  fix : ∀ x ∈ M, (∀ de ∈ DeG (p := p) y M, de x = x) → x ∈ ConstantsAdjoinElement (K := K) (p := p) y
  zY : pt (IntermediateField.inclusion hY z) = y
  fin : (ConstantsAdjoinElement (K := K) (p := p) y).relfinrank M ≠ 0
  nrm : ∀ de : HE.Cl K ≃+* HE.Cl K, (∀ x ∈ ConstantsAdjoinElement (K := K) (p := p) y, de x = x) → M.map de.toRingHom = M
  BaseFieldRangeLe : (algebraMap K (HE.Cl K)).fieldRange ≤ M
  si0 : (0 : kF (K := K) p) ∉ Si ∧ 30 * p ^ 2 ≤ Si.card
  un : ∀ a ∈ Si, IsUnitOffCusps₂ (K := K) (p := p) S T (IntermediateField.inclusion hY z - constantsToIntermediateField (K := K) (p := p) T a)
  Hop : IsOpen (H : Set (HE.GK K))
  kp : ∀ x : Si → ℕ, FiniteFieldReductionSteps.KummerPartnerWithSubgroup (K := K) (p := p) om si H
    (∏ a : Si, (IntermediateField.inclusion hY z - constantsToIntermediateField (K := K) (p := p) T a) ^ x a)
    (∏ a : Si, (y - ((si a : kF (K := K) p) : HE.Cl K)) ^ x a)
  th : ∃ th : Y, Y.toSubfield =
      Subfield.closure (Set.range (fun c => ((constantsToIntermediateField (K := K) (p := p) T c : T) : A)) ∪ {((z : Y) : A), ((th : Y) : A)}) ∧
    ∀ g ∈ H, om g (IntermediateField.inclusion hY z) = IntermediateField.inclusion hY z ∧
      om g (IntermediateField.inclusion hY th) = IntermediateField.inclusion hY th
  HM : ∃ B : Finset (HE.Cl K), (↑B : Set (HE.Cl K)) ⊆ M ∧ ∀ g : HE.GK K, (∀ b ∈ B, g b = b) → g ∈ H
  o1 : ∀ W : ValuationSubring Y, W ≠ ⊤ → ∀ a ∈ Si,
    W.valuation (z - (⟨_, (IntermediateField.algebraMap_mem Y (algebraMap (kF (K := K) p) L a))⟩ : Y)) < 1 →
    ∀ t : Y, W.valuation t < 1 →
      W.valuation t ≤ W.valuation (z - (⟨_, (IntermediateField.algebraMap_mem Y (algebraMap (kF (K := K) p) L a))⟩ : Y))
  oI : ∀ W : ValuationSubring Y, W ≠ ⊤ → 1 < W.valuation z → ∀ t : Y, W.valuation t < 1 → W.valuation t ≤ W.valuation z⁻¹

end PrimeToPHomForm
end G

namespace G

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def LayerFrameConditions {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    {n : ℕ} (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) (g0 : T) (C Y : IntermediateField L A)
    (F' : Subfield (kF (K := K) p)) (s : Y) (e : ℕ) : Prop :=
  (∃ h : (Y : IntermediateField L A) ≤ T, PrimeToPHomForm.Layer T Y ∧ C ≤ Y ∧ PrimeToPHomForm.LayerGenusGeTwo (K := K) (p := p) Y ∧
      Finite F' ∧ 30 * p ^ 2 < Nat.card F' - 1 ∧ 1 ≤ e ∧ (1 - ((s : Y) : A) ^ (Nat.card F' - 1)) ^ e = (g0 : A) ∧
      (∀ t ∈ F', IsUnitOffCusps₂ (K := K) (p := p) S T (IntermediateField.inclusion h s - constantsToIntermediateField (K := K) (p := p) T t)) ∧
      ¬ p ∣ (PrimeToPHomForm.ConstantsAdjoinGenerator (K := K) (p := p) T (IntermediateField.inclusion h s)).relfinrank Y.toSubfield ∧
      ∀ t ∈ F', t ≠ 0 → ∀ W : ValuationSubring Y, W ≠ ⊤ →
        W.valuation (s - ⟨_, IntermediateField.algebraMap_mem Y (algebraMap (kF (K := K) p) L t)⟩) < 1 →
        ∀ u : Y, W.valuation u < 1 →
          W.valuation u ≤ W.valuation (s - ⟨_, IntermediateField.algebraMap_mem Y (algebraMap (kF (K := K) p) L t)⟩))

def GoodLayerLiesInFrameLayer : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    PrimeToPHomSetting p l g ka K L A L0 n S T om F0 S0 →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 →
    IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) →
  ∀ C : IntermediateField L A, PrimeToPHomForm.Layer T C → PrimeToPHomForm.TmL (K := K) (p := p) C g0 → PrimeToPHomForm.LayerGenusGeTwo (K := K) (p := p) C →
  ∃ (Y : IntermediateField L A) (F' : Subfield (kF (K := K) p)) (s : Y) (e : ℕ), LayerFrameConditions S T g0 C Y F' s e

def KummerPartnerAdditiveShift : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    PrimeToPHomSetting p l g ka K L A L0 n S T om F0 S0 →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 →
    IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) →
  ∀ (si : kF (K := K) p →+* kF (K := K) p) (y0 : HE.Cl K), Add.CompatibleRootsCondition (K := K) (p := p) om si g0 y0 →
    Add.CompatibleRootsCondition (K := K) (p := p) om si (1 - g0) (1 - y0) →
  ∀ (C Y : IntermediateField L A) (F' : Subfield (kF (K := K) p)) (s : Y) (e : ℕ) (h : LayerFrameConditions S T g0 C Y F' s e),
  ∃ ys : HE.Cl K, (∀ t ∈ F', Add.CompatibleRootsCondition (K := K) (p := p) om si (IntermediateField.inclusion h.fst s - constantsToIntermediateField (K := K) (p := p) T t)
      (ys - ((si t : kF (K := K) p) : HE.Cl K))) ∧ (1 - ys ^ (Nat.card F' - 1)) ^ e = y0

def ExistsTwistRootFrame : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    PrimeToPHomSetting p l g ka K L A L0 n S T om F0 S0 →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 →
    IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) →
  ∀ (si : kF (K := K) p →+* kF (K := K) p) (y0 : HE.Cl K), Add.CompatibleRootsCondition (K := K) (p := p) om si g0 y0 →
    Add.CompatibleRootsCondition (K := K) (p := p) om si (1 - g0) (1 - y0) →
  ∀ (C Y : IntermediateField L A) (F' : Subfield (kF (K := K) p)) (s : Y) (e : ℕ) (h : LayerFrameConditions S T g0 C Y F' s e)
    (ys : HE.Cl K), (∀ t ∈ F', Add.CompatibleRootsCondition (K := K) (p := p) om si (IntermediateField.inclusion h.fst s - constantsToIntermediateField (K := K) (p := p) T t)
      (ys - ((si t : kF (K := K) p) : HE.Cl K))) → (1 - ys ^ (Nat.card F' - 1)) ^ e = y0 →
  ∃ (j : ℕ) (si1 : kF (K := K) p →+* kF (K := K) p) (y1 : HE.Cl K) (pt : T →+* HE.Cl K) (z : Y) (y : HE.Cl K)
    (M : Subfield (HE.Cl K)) (Si : Finset (kF (K := K) p)) (H : Subgroup (HE.GK K)),
    (∀ c, si c = si1 c ^ (p ^ j)) ∧ y0 = y1 ^ (p ^ j) ∧ y1 ∈ PrimeToPHomForm.ConstantsAdjoinElement (K := K) (p := p) y ∧
    PrimeToPHomForm.LayerFrameData (K := K) (p := p) S om si1 g0 y1 h.fst pt z y M Si H

def ExistsMatchingDeckMap : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    PrimeToPHomSetting p l g ka K L A L0 n S T om F0 S0 →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 →
    IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) →
  ∀ (si1 : kF (K := K) p →+* kF (K := K) p) (y1 : HE.Cl K) (Y : IntermediateField L A) (hY : Y ≤ T)
    (pt : T →+* HE.Cl K) (z : Y) (y : HE.Cl K) (M : Subfield (HE.Cl K)) (Si : Finset (kF (K := K) p))
    (H : Subgroup (HE.GK K)), PrimeToPHomForm.LayerFrameData (K := K) (p := p) S om si1 g0 y1 hY pt z y M Si H →
  ∃ de : HE.Cl K ≃+* HE.Cl K, (∀ x ∈ PrimeToPHomForm.ConstantsAdjoinElement (K := K) (p := p) y, de x = x) ∧
    PrimeToPHomForm.MatchesOnLayer (K := K) (p := p) om si1 hY ((de.toRingHom.comp pt).comp (IntermediateField.inclusion hY).toRingHom)

def MatchingDescendsAfterPower : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    PrimeToPHomSetting p l g ka K L A L0 n S T om F0 S0 →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 →
    IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) →
  ∀ (si : kF (K := K) p →+* kF (K := K) p) (y0 : HE.Cl K), Add.CompatibleRootsCondition (K := K) (p := p) om si g0 y0 →
    Add.CompatibleRootsCondition (K := K) (p := p) om si (1 - g0) (1 - y0) →
  ∀ (C : IntermediateField L A) (hC : PrimeToPHomForm.Layer T C) (hT : PrimeToPHomForm.TmL (K := K) (p := p) C g0),
  ∀ (j : ℕ) (si1 : kF (K := K) p →+* kF (K := K) p) (y1 : HE.Cl K) (Y : IntermediateField L A) (hY : Y ≤ T)
    (pt : T →+* HE.Cl K) (z : Y) (y : HE.Cl K) (M : Subfield (HE.Cl K)) (Si : Finset (kF (K := K) p))
    (H : Subgroup (HE.GK K)), C ≤ Y → (∀ c, si c = si1 c ^ (p ^ j)) → y0 = y1 ^ (p ^ j) →
    y1 ∈ PrimeToPHomForm.ConstantsAdjoinElement (K := K) (p := p) y → PrimeToPHomForm.LayerFrameData (K := K) (p := p) S om si1 g0 y1 hY pt z y M Si H →
  ∀ de : HE.Cl K ≃+* HE.Cl K, (∀ x ∈ PrimeToPHomForm.ConstantsAdjoinElement (K := K) (p := p) y, de x = x) →
    PrimeToPHomForm.MatchesOnLayer (K := K) (p := p) om si1 hY ((de.toRingHom.comp pt).comp (IntermediateField.inclusion hY).toRingHom) →
  ∃ pi : C →+* HE.Cl K, PrimeToPHomForm.OnK (T := T) si pi ∧ pi ⟨(g0 : A), hT.fst⟩ = y0 ∧ PrimeToPHomForm.MatchesOnLayer (K := K) (p := p) om si hC.1 pi

theorem existsMatchingMap_of_parts (hT : GoodLayerLiesInFrameLayer) (hA : KummerPartnerAdditiveShift) (hS : ExistsTwistRootFrame) (hO : ExistsMatchingDeckMap) (hB : MatchingDescendsAfterPower) : ExistsMatchingMapOnLayer := by
  intro p l g ka K _ _ _ _ _ L A _ _ _ _ L0 _ _ _ _ n S T om F0 S0 hM g0 h1 h2 h3 si y0 hk1 hk2 C hC hTl hG
  obtain ⟨Y, F', s, e, hF⟩ := hT p l g ka K L A L0 n S T om F0 S0 hM g0 h1 h2 h3 C hC hTl hG
  obtain ⟨ys, hys, hye⟩ := hA p l g ka K L A L0 n S T om F0 S0 hM g0 h1 h2 h3 si y0 hk1 hk2 C Y F' s e hF
  obtain ⟨j, si1, y1, pt, z, y, M, Si, H, hsi, hy0, hy1, hD⟩ :=
    hS p l g ka K L A L0 n S T om F0 S0 hM g0 h1 h2 h3 si y0 hk1 hk2 C Y F' s e hF ys hys hye
  obtain ⟨de, hde, hMt⟩ := hO p l g ka K L A L0 n S T om F0 S0 hM g0 h1 h2 h3 si1 y1 Y hF.fst pt z y M Si H hD
  exact hB p l g ka K L A L0 n S T om F0 S0 hM g0 h1 h2 h3 si y0 hk1 hk2 C hC hTl j si1 y1 Y hF.fst pt z y M Si H
    hF.snd.2.1 hsi hy0 hy1 hD de hde hMt

end G
end PadicSections
