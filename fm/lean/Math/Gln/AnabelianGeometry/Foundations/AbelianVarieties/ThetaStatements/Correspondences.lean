import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def CarriesFunctionFieldToCurve {K0 Ω : Type} [Field K0] [Field Ω] [Algebra K0 Ω] (C : Cv K0 Ω) (L0 : IntermediateField K0 Ω)
    (g : ℕ) {k Fk : Type} [Field k] [Field Fk] [Algebra k Fk] [Algebra k Ω] (j : Fk →+* C.F)
    (e : HPlace k Fk → C.CurvePlace₂) : Prop :=
  (∀ c : k, j (algebraMap k Fk c) = algebraMap Ω C.F (algebraMap k Ω c)) ∧ C.g = g ∧
    C.FunctionSubfieldOver L0 = j.fieldRange ∧ (∀ v V, V = e v ↔ V.1.comap j = v.1) ∧
    (∀ V, C.IsRationalPointOver L0 V ↔ V ∈ Set.range e) ∧ (∀ v t, IsUnif v t → IsUnif (e v) (j t)) ∧
    ∀ D : HDiv k Fk, LSp (Finsupp.mapDomain e D) = Submodule.span Ω (j '' (LSp D : Set Fk))

def FunctionFieldBecomesCurve : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (F₀ : Subfield Fk) (g : ℕ), IsFunField k Fk →
    IsGenus k Fk (g : ℤ) → 1 ≤ g → Kf (k := k) K F₀ →
    ∃ K' : IntermediateField K Ω, K' ≤ k0 K k Ω ∧ FiniteDimensional K K' ∧
      ∀ (K'' : IntermediateField K Ω) (hK : K'' ≤ k0 K k Ω), K' ≤ K'' → FiniteDimensional K K'' →
        ∃ (C : Cv K'' Ω) (j : Fk →+* C.F) (e : HPlace k Fk → C.CurvePlace₂), C.IsCurveModelWithThetaCharacteristic ∧
          C.F₀ = Subfield.closure (Set.range (algebraMap K'' C.F) ∪ j '' (F₀ : Set Fk)) ∧
          CarriesFunctionFieldToCurve C (IntermediateField.extendScalars hK) g j e

def JacobianMapsAreCorrespondences : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
  ∀ (C C' : Cv K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (Φ' : C'.Frm) (d' : C'.Dv → Ω)
    (η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ) (iJ' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F))
    (Fk Fk' : Type) [Field Fk] [Field Fk'] [Algebra k Fk] [Algebra k Fk'] (j : Fk →+* C.F)
    (e : HPlace k Fk → C.CurvePlace₂) (j' : Fk' →+* C'.F) (e' : HPlace k Fk' → C'.CurvePlace₂),
    C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic → C.IsJacobianData (k0 K k Ω) T Φ d η iJ → C'.IsJacobianData (k0 K k Ω) T' Φ' d' η' iJ' →
    IsFunField k Fk → IsFunField k Fk' → CarriesFunctionFieldToCurve C (k0 K k Ω) C.g j e → CarriesFunctionFieldToCurve C' (k0 K k Ω) C'.g j' e' →
    ∀ u ∈ Hom k T T', ∃ (n r : ℕ) (E : Fin r → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra k (E i)),
      (∀ i, IsFunField k (E i)) ∧ ∃ (a : ∀ i, Fk →ₐ[k] E i) (b : ∀ i, Fk' →ₐ[k] E i) (c : Fin r → ℤ),
        ∀ (D : HDiv k Fk) (D' : ∀ i, HDiv k (E i)) (D'' : Fin r → HDiv k Fk') (X : T.M) (X' : T'.M),
          (iJ X : C.Dv) = Finsupp.mapDomain e D → (∀ i, IsDivisorPullback₂ (a i) D (D' i) ∧ IsDivisorPushforward (b i) (D' i) (D'' i)) →
          (iJ' X' : C'.Dv) = Finsupp.mapDomain e' (∑ i, c i • D'' i) →
            p ^ n • u (cl T X) = cl T' X'

def CorrespondenceKeepsDegreeZero : Prop :=
  ∀ (k F E F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Field F'] [Algebra k F]
    [Algebra k E] [Algebra k F'], IsFunField k F → IsFunField k E → IsFunField k F' →
    ∀ (a : F →ₐ[k] E) (b : F' →ₐ[k] E) (D : HDiv k F) (D' : HDiv k E) (D'' : HDiv k F'),
      IsDivisorPullback₂ a D D' → IsDivisorPushforward b D' D'' → D.deg = 0 → D''.deg = 0

def ZarhinCorrespondenceImplication : Prop :=
  Jac → FunctionFieldBecomesCurve → JacobianPointsPassToProducts → ExistsTorsionBasisWithWeilPairing → TateCommutantStatement → HomFinitelyGeneratedIntegral → JacobianMapsAreCorrespondences → TorsionMapsHaveIntegralMatrices → AutomorphismMatrixIsSimilitude → CorrespondenceKeepsDegreeZero → PuE → PhE → PadicSections.G.ThetaVarieties.Dv → GaloisActionFirstClause → PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement →
    PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement → ZarhinJacobianStatement

end PadicSections.G.ZarhinThetaJacobians
