import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.FrobeniusTwist
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.BaseChange

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower
namespace CurveModelDescent

open B HR ModelTowerLift

def ModelTowerBaseChange : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F)
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F), IsHyperbolicCurveData (HE.Cl K) L A g S → IsInertiaMarking F c l S al →
  ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (HR.kF (K := K) p) L₁) (jL : L₁ →+* L)
    (S₁ : Fin n → HPlace (HR.kF (K := K) p) L₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (HR.kF (K := K) p) (HR.kF (K := K) p).subtype L₁ jL S₁ →
  ∃ (A₁ : Type) (_ : Field A₁) (_ : Algebra L₁ A₁) (io : twT (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁) →+* twT (HE.Cl K) L A l (Set.range S))
    (al₁ : towerGaloisGroup₂ (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁) ≃ₜ* F),
    IsHyperbolicCurveData (HR.kF (K := K) p) L₁ A₁ g S₁ ∧ IsInertiaMarking F c l S₁ al₁ ∧
    (∀ x : L₁, io (algebraMap L₁ _ x) = algebraMap L _ (jL x)) ∧
    (∀ y, y ∈ T0 (A := A) (l := l) S jL ↔ ∃ y₁, io y₁ = y) ∧
    ∀ σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S), ∃ σ₁ : towerGaloisGroup₂ (HR.kF (K := K) p) L₁ A₁ l (Set.range S₁),
      (∀ y₁, io (σ₁ y₁) = σ (io y₁)) ∧ al₁ σ₁ = al σ

def ModelIsoPreservingConstantsExists : Prop :=
  ∀ (p l n g : ℕ) (Si : Set ℕ), p.Prime → l.Prime → p ≠ l → (∀ q ∈ Si, q.Prime) → l ∈ Si → p ∉ Si → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π → IsTopologicallyFinitelyGenerated π.ker →
  ∀ (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → InertiaInnerOutside π S₀ →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S₀) → IsDensePlaceSet p PL →
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧
    ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L A)
      (S : Fin n → HPlace (kF (K := K) p) L), IsHyperbolicCurveData (kF (K := K) p) L A g S ∧
    ∃ al : sigmaGaloisGroup (kF (K := K) p) L A Si (Set.range S) ≃ₜ* π.ker, IsSigmaMarking π.ker c Si S al ∧
    ∃ ph : sgT (kF (K := K) p) L A Si (Set.range S) ≃+* sgT (kF (K := K) p) L A Si (Set.range S),
      isSigmaFrobenius (p ^ d) ph ∧ ∃ e : E, HE.Fr p (π e) u d ∧ SigmaMarkingIntertwines π.ker Si S ph al e) →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L),
    IsHyperbolicCurveData (HE.Cl K) L A g S → ∀ mA : HE.GK K → L ≃+* L, IsBaseCurveSolution (A := A) l π c S mA →
  ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (kF (K := K) p) L₁) (jL : L₁ →+* L) (S₁ : Fin n → HPlace (kF (K := K) p) L₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (kF (K := K) p) (kF (K := K) p).subtype L₁ jL S₁ →
  ∀ (LN AN : Type) [Field LN] [Field AN] [Algebra (HE.Cl K) LN] [Algebra LN AN] (SN : Fin n → HPlace (HE.Cl K) LN),
    IsHyperbolicCurveData (HE.Cl K) LN AN g SN → ∀ mAN : HE.GK K → LN ≃+* LN, IsBaseCurveSolution (A := AN) l π c SN mAN →
  ∀ (LN₁ : Type) (_ : Field LN₁) (_ : Algebra (kF (K := K) p) LN₁) (jLN : LN₁ →+* LN) (SN₁ : Fin n → HPlace (kF (K := K) p) LN₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) LN SN (kF (K := K) p) (kF (K := K) p).subtype LN₁ jLN SN₁ →
  (∀ (g₁ : HE.GK K) (x : L₁), ∃ y : L₁, mA g₁ (jL x) = jL y) → (∀ (g₁ : HE.GK K) (x : LN₁), ∃ y : LN₁, mAN g₁ (jLN x) = jLN y) →
  ∃ th₀ : L₁ ≃+* LN₁,
    (∀ a : kF (K := K) p, ∃ b : kF (K := K) p, th₀ (algebraMap _ L₁ a) = algebraMap _ LN₁ b) ∧
    (∀ b : kF (K := K) p, ∃ a : kF (K := K) p, th₀ (algebraMap _ L₁ a) = algebraMap _ LN₁ b) ∧
    (∀ i, (SN₁ i).1 = (S₁ i).1.comap th₀.symm.toRingHom) ∧
    ∀ (g₁ : HE.GK K) (x y : L₁), mA g₁ (jL x) = jL y → mAN g₁ (jLN (th₀ x)) = jLN (th₀ y)

def ModelIsoTwist : Prop :=
  ∀ (p n g : ℕ) (K : Type) [Field K], p.Prime →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L),
    IsHyperbolicCurveData (HE.Cl K) L A g S → ∀ mA : HE.GK K → L ≃+* L, IsCurveGaloisAction S mA →
  ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (kF (K := K) p) L₁) (jL : L₁ →+* L) (S₁ : Fin n → HPlace (kF (K := K) p) L₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (kF (K := K) p) (kF (K := K) p).subtype L₁ jL S₁ →
  ∀ (LN AN : Type) [Field LN] [Field AN] [Algebra (HE.Cl K) LN] [Algebra LN AN] (SN : Fin n → HPlace (HE.Cl K) LN),
    IsHyperbolicCurveData (HE.Cl K) LN AN g SN → ∀ mAN : HE.GK K → LN ≃+* LN, IsCurveGaloisAction SN mAN →
  ∀ (LN₁ : Type) (_ : Field LN₁) (_ : Algebra (kF (K := K) p) LN₁) (jLN : LN₁ →+* LN) (SN₁ : Fin n → HPlace (kF (K := K) p) LN₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) LN SN (kF (K := K) p) (kF (K := K) p).subtype LN₁ jLN SN₁ →
  (∀ (g₁ : HE.GK K) (x : L₁), ∃ y : L₁, mA g₁ (jL x) = jL y) → (∀ (g₁ : HE.GK K) (x : LN₁), ∃ y : LN₁, mAN g₁ (jLN x) = jLN y) →
  ∀ th₀ : L₁ ≃+* LN₁,
    (∀ a : kF (K := K) p, ∃ b : kF (K := K) p, th₀ (algebraMap _ L₁ a) = algebraMap _ LN₁ b) →
    (∀ b : kF (K := K) p, ∃ a : kF (K := K) p, th₀ (algebraMap _ L₁ a) = algebraMap _ LN₁ b) →
    (∀ i, (SN₁ i).1 = (S₁ i).1.comap th₀.symm.toRingHom) →
    (∀ (g₁ : HE.GK K) (x y : L₁), mA g₁ (jL x) = jL y → mAN g₁ (jLN (th₀ x)) = jLN (th₀ y)) →
  ∃ (e : ℕ) (th₁ : L₁ ≃+* LN₁),
    ((∀ a : kF (K := K) p, th₁ (algebraMap _ L₁ a) = algebraMap _ LN₁ (a ^ (p ^ e))) ∨
      (∀ a : kF (K := K) p, th₁ (algebraMap _ L₁ (a ^ (p ^ e))) = algebraMap _ LN₁ a)) ∧
    (∀ i, (SN₁ i).1 = (S₁ i).1.comap th₁.symm.toRingHom) ∧
    ∀ (g₁ : HE.GK K) (x y : L₁), mA g₁ (jL x) = jL y → mAN g₁ (jLN (th₁ x)) = jLN (th₁ y)

theorem modelIsoOverFrobeniusPower_of (hC : ModelIsoPreservingConstantsExists) (hA : ModelIsoTwist) : ModelIsoOverFrobeniusPower := by
  intro p l n g Si hp hl hpl hSi hlSi hpSi hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
    L A _ _ _ _ S hCv mA hBa L₁ f1 a1 jL S₁ hM LN AN _ _ _ _ SN hCN mAN hBN LN₁ f2 a2 jLN SN₁ hMN k1 k2
  obtain ⟨th₀, h1, h2, h3, h4⟩ := hC p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL
    hDen hDat L A S hCv mA hBa L₁ f1 a1 jL S₁ hM LN AN SN hCN mAN hBN LN₁ f2 a2 jLN SN₁ hMN k1 k2
  exact hA p n g K hp L A S hCv mA hBa.1 L₁ f1 a1 jL S₁ hM LN AN SN hCN mAN hBN.1 LN₁ f2 a2 jLN SN₁ hMN k1 k2 th₀ h1 h2 h3 h4

end CurveModelDescent
end ProSigmaTower
end G
end PadicSections
