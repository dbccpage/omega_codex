import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.Reconstruction

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
section
variable {k : Type} [Field k] {n : ℕ} (X : Cu k n)
def Cu.ad {s : ℕ} (P : Fin (s + 1) → HPlace k X.L) : Cu k (s + n + 1) :=
  { L := X.L, A := X.A, S := Fin.cons (P 0) (Fin.append (Fin.tail P) X.S) }
end
section
variable {p : ℕ} {K : Type} [Field K] (Β : BadPlacesBaseData p K)
def BadPlacesBaseData.OKd (l : ℕ) : Prop := IsDensePlaceSet p {u | HE.below u ∉ Β.S₀} ∧ ⊤ ∈ Β.S₀ ∧ (∀ v, HE.below (Β.up v) = v) ∧
  (∀ v ∉ Β.S₀, HE.DegIs p (Β.up v) (Β.dg v)) ∧ (∀ b, Β.ze (b + 1) ^ l = Β.ze b) ∧ ∀ b, IsPrimitiveRoot (Β.ze b) (l ^ b)
end
end
end LabelledCurveModuli

namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section
section
variable {k : Type} [Field k] {n : ℕ} (X : Cu k n) (g : ℕ)
def IsAdditionalMarkingBasis {s : ℕ} (P : Fin (s + 1) → HPlace k X.L) (x : ℕ → X.L) (y : CanonicalBasisIndex g (s + n) → k) : Prop :=
  Function.Injective (X.ad P).S ∧ (X.ad P).IsCanonicalBasis g x y
abbrev I0 (g n : ℕ) : Type := CanonicalBasisIndex g (2 * g + 2 + n)
def TT (𝓛 : Finset (MvPolynomial (I0 g n) ℤ)) : Set (Fin (2 * g + 2 + 1) → HPlace k X.L) :=
  {P | ∃ x y, IsAdditionalMarkingBasis X g P x y ∧ ∀ F ∈ 𝓛, MvPolynomial.aeval y F = 0}
def chowFormCoeff {ι : Type} [Fintype ι] {N : ℕ} (y : Fin N → ι → k) (m : Option ι → Fin (N + 1)) : k :=
  MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ))
    (∏ a, (MvPolynomial.X none - ∑ i, MvPolynomial.C (y a i) * MvPolynomial.X (some i)))
def IsChowFormCode (𝓛 : Finset (MvPolynomial (I0 g n) ℤ)) (N : ℕ) (c : (Option (I0 g n) → Fin (N + 1)) → k) : Prop :=
  ∃ (e : Fin N → Fin (2 * g + 2 + 1) → HPlace k X.L) (x : Fin N → ℕ → X.L) (y : Fin N → I0 g n → k), Function.Injective e ∧ Set.range e = TT X g 𝓛 ∧ (∀ a, IsAdditionalMarkingBasis X g (e a) (x a) (y a)) ∧ c = chowFormCoeff y
def ChowCoordinateStatement : Prop := ∀ (k k' ι : Type) [Field k] [Field k'] [Fintype ι] (N : ℕ) (J : k →+* k'), (∀ y : Fin N → ι → k, chowFormCoeff (fun a => J ∘ y a) = J ∘ chowFormCoeff y) ∧
  (∀ y y' : Fin N → ι → k, chowFormCoeff y = chowFormCoeff y' ↔ ∃ σ : Equiv.Perm (Fin N), y' = y ∘ σ) ∧
  (IsAlgClosed k → ∀ (y' : Fin N → ι → k') c, chowFormCoeff y' = J ∘ c → ∃ y : Fin N → ι → k, ∀ a, y' a = J ∘ y a)
end
variable {n : ℕ} {p : ℕ} {K : Type} [Field K] (Β : BadPlacesBaseData p K) (X : ValuationSubring K → Cu (kF (K := K) p) n) (ph : ∀ v, (X v).A ≃+* (X v).A)
def ExistsCurveWithGoodReductions (l g : ℕ) : Prop := ∃ Y : Cu (HE.Cl K) n, IsHyperbolicCurveData _ Y.L Y.A g Y.S ∧ (∀ s : HE.GK K, ∃ φ, Y.FixesLabelledPlacesOver φ s) ∧
  ∀ v ∉ Β.S₀, ∃ (W : ValuationSubring (twT _ Y.L Y.A l (Set.range Y.S))) (X' : Cu (kF (K := K) p) n) (r : _) (be : _)
    (θ : X'.L ≃+* (X v).L) (s : kF (K := K) p ≃+* kF (K := K) p), (∀ c, algebraMap Y.L _ (algebraMap _ Y.L c) ∈ W ↔ c ∈ Β.up v) ∧
    TowerReductionStatements.IsGoodTowerReduction (A' := X'.A) p l g Y.S W X'.S r be ∧ IsLabelledHomOver X' (X v) s θ ∧
    ∀ ψ, GrdKeeps (Β.up v) ψ → GrdKeeps (Β.up v) ψ.symm → W.comap ψ.toRingHom = W
def ForAllMarkedCurveSystems (P : ∀ (p l g n : ℕ) (K : Type) [Field K] (_ : BadPlacesBaseData p K) (X : ValuationSubring K → Cu (kF (K := K) p) n)
    (_ : ∀ v, (X v).A ≃+* (X v).A), Prop) : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], IsFunField ka K →
  ∀ Β X ph, Β.OKd l → Loc Β X ph g → P p l g n K Β X ph
def HyperbolicCurveReconstruction : Prop := ForAllMarkedCurveSystems fun _ l g _ _ _ Β X ph => A0 Β X ph l → Mod Β X ph l → ExistsCurveWithGoodReductions Β X l g
def FrobeniusFixesTuples (g : ℕ) (𝓛 : Finset (MvPolynomial (I0 g n) ℤ)) (N : ℕ) (c : ValuationSubring K → (Option (I0 g n) → Fin (N + 1)) → kF (K := K) p) : Prop :=
  1 ≤ N ∧ Rat Β c ∧ ∃ (S₁ : Set (ValuationSubring K)) (V : Subgroup (HE.GK K)), S₁.Finite ∧ IsOpen (V : Set (HE.GK K)) ∧ ∀ v ∉ S₁,
    v ∉ Β.S₀ → IsChowFormCode (X v) g 𝓛 N (c v) ∧ ∀ s a, ∀ h ∈ V, Β.IsFrobeniusAtConjugate v s a h → ∀ P ∈ TT (X v) g 𝓛, ∀ j, (X v).CarriesPlaceTo₂ (ph v ^ a) (P j) (P j)
def ExistsFixedTupleInvariants : Prop := ForAllMarkedCurveSystems fun _ l g _ _ _ Β X ph => Mod Β X ph l → ∃ 𝓛 N c, FrobeniusFixesTuples Β X ph g 𝓛 N c ∧ SymbolSetClause Β c l
def FixedTuplesGiveGoodReductionCurve : Prop := ForAllMarkedCurveSystems fun _ l g _ _ _ Β X ph => A0 Β X ph l → ∀ 𝓛 N c, FrobeniusFixesTuples Β X ph g 𝓛 N c → MonicRootNormClause Β c l → ExistsCurveWithGoodReductions Β X l g
end
end AdditionalMarkingTuples
end G
end PadicSections
