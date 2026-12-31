import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.CurveIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def ActionPreservesModel : Prop :=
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
  (∀ (g₁ : HE.GK K) (x : L₁), ∃ y : L₁, mA g₁ (jL x) = jL y)

def ModelIsoOverFrobeniusPower : Prop :=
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
  ∃ (e : ℕ) (th₁ : L₁ ≃+* LN₁),
    ((∀ a : kF (K := K) p, th₁ (algebraMap _ L₁ a) = algebraMap _ LN₁ (a ^ (p ^ e))) ∨
      (∀ a : kF (K := K) p, th₁ (algebraMap _ L₁ (a ^ (p ^ e))) = algebraMap _ LN₁ a)) ∧
    (∀ i, (SN₁ i).1 = (S₁ i).1.comap th₁.symm.toRingHom) ∧
    ∀ (g₁ : HE.GK K) (x y : L₁), mA g₁ (jL x) = jL y → mAN g₁ (jLN (th₁ x)) = jLN (th₁ y)

def CurveIsoOfModelIso : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K], p.Prime →
  ∀ (L LN : Type) [Field L] [Field LN] [Algebra (HE.Cl K) L] [Algebra (HE.Cl K) LN]
    (S : Fin n → HPlace (HE.Cl K) L) (SN : Fin n → HPlace (HE.Cl K) LN) (mA : HE.GK K → L ≃+* L) (mAN : HE.GK K → LN ≃+* LN),
    IsCurveGaloisAction S mA → IsCurveGaloisAction SN mAN →
  ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (kF (K := K) p) L₁) (jL : L₁ →+* L) (S₁ : Fin n → HPlace (kF (K := K) p) L₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (kF (K := K) p) (kF (K := K) p).subtype L₁ jL S₁ →
  ∀ (LN₁ : Type) (_ : Field LN₁) (_ : Algebra (kF (K := K) p) LN₁) (jLN : LN₁ →+* LN) (SN₁ : Fin n → HPlace (kF (K := K) p) LN₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) LN SN (kF (K := K) p) (kF (K := K) p).subtype LN₁ jLN SN₁ →
  (∀ (g₁ : HE.GK K) (x : L₁), ∃ y : L₁, mA g₁ (jL x) = jL y) → (∀ (g₁ : HE.GK K) (x : LN₁), ∃ y : LN₁, mAN g₁ (jLN x) = jLN y) →
  ∀ (e : ℕ) (th₁ : L₁ ≃+* LN₁),
    ((∀ a : kF (K := K) p, th₁ (algebraMap _ L₁ a) = algebraMap _ LN₁ (a ^ (p ^ e))) ∨
      (∀ a : kF (K := K) p, th₁ (algebraMap _ L₁ (a ^ (p ^ e))) = algebraMap _ LN₁ a)) →
    (∀ i, (SN₁ i).1 = (S₁ i).1.comap th₁.symm.toRingHom) →
    (∀ (g₁ : HE.GK K) (x y : L₁), mA g₁ (jL x) = jL y → mAN g₁ (jLN (th₁ x)) = jLN (th₁ y)) →
  ∃ thL : L ≃+* LN, PreservesConstants (K := K) thL ∧ (∀ i, (SN i).1 = (S i).1.comap thL.symm.toRingHom) ∧
    ∀ (g₁ : HE.GK K) (y : L), thL (mA g₁ y) = mAN g₁ (thL y)

theorem modelCurveIso_of_steps (hK : ActionPreservesModel) (hD : ModelIsoOverFrobeniusPower) (hU : CurveIsoOfModelIso) : ModelCurveIso := by
  intro p l n g Si hp hl hpl hSi hlSi hpSi hn ka K _ _ _ _ _ hK' E _ _ _ _ _ _ π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
    L A _ _ _ _ S hCv mA hBa hm LN AN _ _ _ _ SN hCN mAN hBN hmN
  obtain ⟨L₁, f1, a1, jL, S₁, hM⟩ := hm
  obtain ⟨LN₁, f2, a2, jLN, SN₁, hMN⟩ := hmN
  have k1 := hK p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK' E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
    L A S hCv mA hBa L₁ f1 a1 jL S₁ hM
  have k2 := hK p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK' E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
    LN AN SN hCN mAN hBN LN₁ f2 a2 jLN SN₁ hMN
  obtain ⟨e, th₁, h1, h2, h3⟩ := hD p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK' E π hπ hπs hfg c S₀ hS₀ hInn PL hPL
    hDen hDat L A S hCv mA hBa L₁ f1 a1 jL S₁ hM LN AN SN hCN mAN hBN LN₁ f2 a2 jLN SN₁ hMN k1 k2
  exact hU p n K hp L LN S SN mA mAN hBa.1 hBN.1 L₁ f1 a1 jL S₁ hM LN₁ f2 a2 jLN SN₁ hMN k1 k2 e th₁ h1 h2 h3

end ProSigmaTower
end G
end PadicSections
