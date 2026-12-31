import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PrimeToPHomForm.Frame
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Hypotheses
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.OrderCondition
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace PrimeToPHomForm

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

variable {K : Type} [Field K] {p : ℕ}

def C0 (k0 : Subfield (HE.Cl K)) (y th : HE.Cl K) : IntermediateField (InverseFrobeniusLinearOrders.RationalBaseField₂ k0 y) (HE.Cl K) :=
  IntermediateField.adjoin (InverseFrobeniusLinearOrders.RationalBaseField₂ k0 y) {th}

def IsOrdinaryKummerGenerator [Fact p.Prime] (F : Subfield (HE.Cl K)) (y w : HE.Cl K) : Prop :=
  w ∈ Adm (p := p) F ∧ ∃ (th : HE.Cl K) (n : ℕ) (k1 : Subfield (HE.Cl K)), Finite k1 ∧ k1 ≤ kF (K := K) p ∧
    F = Subfield.closure ((kF (K := K) p : Set (HE.Cl K)) ∪ {y, th}) ∧ ¬ p ∣ n ∧ 1 ≤ n ∧
    w ^ n ∈ Subfield.closure ((k1 : Set (HE.Cl K)) ∪ {y, th}) ∧ (∃ h : w ^ n ∈ F, DivBy n (⟨w ^ n, h⟩ : F)) ∧
    ∀ (k0 : Subfield (HE.Cl K)) [Finite k0], k1 ≤ k0 → k0 ≤ kF (K := K) p → n ∣ Nat.card k0 - 1 →
      ∀ om' : KummerReductionSourceData.TeichmullerMapData k0 p, KummerReductionSourceData.IsAdditiveModMaximalIdeal om' → ∀ Fs : Finset k0, Fs.Nonempty →
        (∀ yC ∈ InverseFrobeniusLinearOrders.ElementsEqualTo (C0 k0 y th) y, ∀ v ∈ KummerReductionSourceData.PlacesOverSubfield (K := C0 k0 y th) k0, v ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs →
          ∀ t ∈ InverseFrobeniusLinearOrders.ElementsEqualTo (C0 k0 y th) (w ^ n), v.valuation t = 1) →
        (∀ yC ∈ InverseFrobeniusLinearOrders.ElementsEqualTo (C0 k0 y th) y, ∀ v ∈ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs, Nat.card (IsLocalRing.ResidueField v) = Nat.card k0) →
        ∀ (hk : kF (K := K) p ≤ F) (ga : ℤ), @B.IsGenus (kF (K := K) p) F _ _ (Subfield.inclusion hk).toAlgebra ga →
          InverseFrobeniusLinearOrders.Ord om' (C0 k0 y th) Fs n (w ^ n) ga

end PrimeToPHomForm

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def OrdinaryWordDichotomy : Prop :=
  InverseFrobeniusLinearOrders.QuotientMembershipStatement →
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
  ∀ (hp : Fact p.Prime) (w : HE.Cl K), PrimeToPHomForm.IsOrdinaryKummerGenerator (p := p) (PrimeToPHomForm.LayerImageSubfield hY pt) y w →
  ∃ de : HE.Cl K ≃+* HE.Cl K, (∀ x ∈ PrimeToPHomForm.ConstantsAdjoinElement (K := K) (p := p) y, de x = x) ∧
    (w ∈ PrimeToPHomForm.Xd' (K := K) (p := p) om si1 pt (PrimeToPHomForm.LayerImageSubfield hY pt) M de ∨
      (w ∈ PrimeToPHomForm.AdmissibleQuotientSet (p := p) (PrimeToPHomForm.LayerImageSubfield hY pt) M de ∧ ∃ c ∈ PrimeToPHomForm.LayerImageSubfield hY pt, de c ≠ c))

end G
end PadicSections
