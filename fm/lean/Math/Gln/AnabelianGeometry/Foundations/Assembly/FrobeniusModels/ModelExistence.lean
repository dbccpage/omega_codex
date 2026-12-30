import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Construction

noncomputable section

namespace PadicSections
namespace G
namespace WittFunctionFieldModel

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace

def MDb (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (y : K) (Fs : Finset k) (th : K)
    (Fb : Polynomial (Polynomial k)) : Prop :=
  Transcendental k y ∧ (0 : k) ∉ Fs ∧ IntermediateField.adjoin k {y, th} = ⊤ ∧
  (Fb.Monic ∧ Fb.natDegree = Module.finrank (IntermediateField.adjoin k {y}) K ∧
    (Fb.map (Polynomial.aeval y).toRingHom).eval th = 0 ∧
    ∃ u ∈ Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th},
      u * (Fb.derivative.map (Polynomial.aeval y).toRingHom).eval th = 1)

def FactsHold : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb → ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ (q : ℕ) [NeZero q], q = Nat.card k →
    Facts om q Fs Fb

def PolynomialInGeneratorsOffSupport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb → ∀ b : K, b ≠ 0 → (∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ NonUnitPlacesOfTranslates k y Fs → v.valuation b = 1) →
    ∃ P : MvPolynomial (Fin 3) k, MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] P = b

def GeoOfAx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb → ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ (q : ℕ) [NeZero q], q = Nat.card k →
    ∀ (I : Type) [Fintype I] (hP : I → MvPolynomial (Fin 3) k) (hf : Facts om q Fs Fb),
    (GeoOf om hP hf).IsGeometricModel

def GeoOfTr : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb → ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ (q : ℕ) [NeZero q], q = Nat.card k →
    ∀ (I : Type) [Fintype I] (h : I → K),
    (∀ i, h i ≠ 0 ∧ ∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ NonUnitPlacesOfTranslates k y Fs → v.valuation (h i) = 1) →
    ∀ (hP : I → MvPolynomial (Fin 3) k), (∀ i, MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] (hP i) = h i) →
    ∀ hf : Facts om q Fs Fb, ModelConstruction.TrG om h (NonUnitPlacesOfTranslates k y Fs) (GeoOf om hP hf)

theorem geometric_model_of_parts (h1 : FactsHold) (h2 : GeoOfAx) (h3 : GeoOfTr) (h4 : PolynomialInGeneratorsOffSupport) : ModelConstruction.MkG := by
  intro p _ k K _ _ _ _ _ hK y Fs th hMD I _ h hh om ha q _ hq
  obtain ⟨hA, hB, hC, Fb, hD⟩ := hMD
  have hb : MDb k y Fs th Fb := ⟨hA, hB, hC, hD⟩
  choose hP hPs using fun i => h4 p k K hK y Fs th Fb hb (h i) (hh i).1 (hh i).2
  have hf := h1 p k K hK y Fs th Fb hb om ha q hq
  exact ⟨GeoOf om hP hf, h2 p k K hK y Fs th Fb hb om ha q hq I hP hf,
    h3 p k K hK y Fs th Fb hb om ha q hq I h hh hP hPs hf⟩

end WittFunctionFieldModel
end G
end PadicSections
