import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section U

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (K k Ω) in
def restrictScalarsAutHom : (Ω ≃ₐ[k] Ω) →* (Ω ≃ₐ[K] Ω) where
  toFun σ := σ.restrictScalars K
  map_one' := rfl
  map_mul' _ _ := rfl

variable (k) in
def ThetaDataBaseChange.thetaDataAlgebraicBaseChange (T : ThetaVarietyData K Ω) : ThetaVarietyData k Ω where
  M := T.M
  ag := T.ag
  act := DistribMulAction.compHom T.M (restrictScalarsAutHom K k Ω)
  Λ := T.Λ
  ϑ := T.ϑ
  c := T.c
  χ := T.χ
  fl := fun X => IntermediateField.adjoin k (T.fl X : Set Ω)
  red := T.red

variable (k) in
def Cv.curveAlgebraicBaseChange (C : Cv K Ω) : Cv k Ω :=
  letI : Algebra k C.F := ((algebraMap Ω C.F).comp (algebraMap k Ω)).toAlgebra
  haveI : IsScalarTower k Ω C.F := IsScalarTower.of_algebraMap_eq' rfl
  { F := C.F
    F₀ := C.FunctionSubfieldOver (k0 K k Ω)
    g := C.g
    inf := C.inf
    κ := C.κ
    lift := fun σ => C.lift (restrictScalarsAutHom K k Ω σ) }

end U

def BcK : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  IsUniversalDomain p k k Ω ∧ (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).IsThetaVariety p k h ∧
    (∀ (n : ℕ) (A : T.M), (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).Sec (k0 k k Ω) n A = T.Sec (k0 K k Ω) n A) ∧
    (∀ X : T.M, (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).IsFixedOverSubfield (k0 k k Ω) X ↔ T.IsFixedOverSubfield (k0 K k Ω) X) ∧
    (∀ X : T.M, (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).Gen h (k0 k k Ω) X ↔ T.Gen h (k0 K k Ω) X) ∧
    ∀ (r : ℕ) (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M),
      ZarhinThetaJacobians.PointsGenerateAfterReduction k T E z → ZarhinThetaJacobians.PointsGenerateAfterReduction k (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) E z

def AlgebraicBaseChangeProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (h' : ℕ) (T' : ThetaVarietyData K Ω), T'.IsThetaVariety p k h' →
  ZarhinThetaJacobians.Hom k (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T') = ZarhinThetaJacobians.Hom k T T' ∧
    ∀ (u : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T') (u' : ZarhinThetaJacobians.ThetaQuotientGroup T' →+ ZarhinThetaJacobians.ThetaQuotientGroup T),
      ZarhinThetaJacobians.IsHeightPairingAdjoint k (T := ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) (T' := ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T') u u' ↔ ZarhinThetaJacobians.IsHeightPairingAdjoint k u u'

def UpJ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω,
  (C.IsCurveModel → (Cv.curveAlgebraicBaseChange k C).IsCurveModel) ∧ (C.IsCurveModelWithThetaCharacteristic → (Cv.curveAlgebraicBaseChange k C).IsCurveModelWithThetaCharacteristic) ∧
  (C.IsCurveModel → ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
      (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d η i → ∀ Φ' : (Cv.curveAlgebraicBaseChange k C).Frm, Φ'.t = Φ.t → Φ'.lt = Φ.lt → Φ'.D₀ = Φ.D₀ →
      (Cv.curveAlgebraicBaseChange k C).IsJacobianData (k0 k k Ω) (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) Φ' d η i) ∧
  (C.IsCurveModel → ∀ (g : ℕ) (Fk : Type) [Field Fk] [Algebra k Fk] (j : Fk →+* C.F) (e : B.HPlace k Fk → C.CurvePlace₂),
    ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 K k Ω) g j e → ZarhinThetaJacobians.CarriesFunctionFieldToCurve (Cv.curveAlgebraicBaseChange k C) (k0 k k Ω) g j e)

section M

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def CommutesWithGaloisLifts (C C₁ : Cv K Ω) (j : C.F →ₐ[Ω] C₁.F) : Prop :=
  ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → ∀ f : C.F, j ((C.lift σ).σ f) = (C₁.lift σ).σ (j f)

def und {C C₁ : Cv K Ω} (j : C.F →ₐ[Ω] C₁.F) (W : C₁.CurvePlace₂) : C.CurvePlace₂ :=
  if h : ∃ V : C.CurvePlace₂, V.1 = W.1.comap (j : C.F →+* C₁.F) then Classical.choose h else C.inf

variable (k) in
def IsFrobeniusTwistMap (p i : ℕ) (C C₁ : Cv K Ω) (j : C.F →ₐ[Ω] C₁.F) : Prop :=
  CommutesWithGaloisLifts k C C₁ j ∧ ∀ x : C₁.F, x ∈ j.range ↔ ∃ y : C₁.F, x = y ^ p ^ i

end M

def FunctionFieldMapProperties : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C C₁ : Cv K Ω, C.IsCurveModel → C₁.IsCurveModel →
  ∀ j : C.F →ₐ[Ω] C₁.F, CommutesWithGaloisLifts k C C₁ j →
    (j : C.F →+* C₁.F).Finite ∧ (∀ W : C₁.CurvePlace₂, (und j W).1 = W.1.comap (j : C.F →+* C₁.F)) ∧
    (∀ f : C.F, j f ∈ C₁.FunctionSubfieldOver (k0 K k Ω) → f ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧
    (∀ L : IntermediateField K Ω, k0 K k Ω ≤ L → ∀ f ∈ C.FunctionSubfieldOver L, j f ∈ C₁.FunctionSubfieldOver L) ∧
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → ∀ W : C₁.CurvePlace₂, und j (C₁.gp σ W) = C.gp σ (und j W)) ∧
    (∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
      (u₁ : ValuationSubring C₁.F) (rd₁ : u₁ →+* C₁.F) (rp₁ : C₁.CurvePlace₂ → C₁.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C₁.IsCurveReductionAlong (k0 K k Ω) s u₁ rd₁ rp₁ →
      ∀ W : C₁.CurvePlace₂, und j (rp₁ W) = rp (und j W)) ∧
    ∀ (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π → Mor k C₁ T (π ∘ und j)

def CurveMapExistence : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel →
  ∀ (g g₁ : ℕ) (Fk Fk₁ : Type) [Field Fk] [Field Fk₁] [Algebra k Fk] [Algebra k Fk₁],
    B.IsFunField k Fk → B.IsFunField k Fk₁ →
  ∀ (j : Fk →+* C.F) (e : B.HPlace k Fk → C.CurvePlace₂) (j₁ : Fk₁ →+* C₁.F) (e₁ : B.HPlace k Fk₁ → C₁.CurvePlace₂),
    ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 k k Ω) g j e → ZarhinThetaJacobians.CarriesFunctionFieldToCurve C₁ (k0 k k Ω) g₁ j₁ e₁ → ∀ a : Fk →ₐ[k] Fk₁,
  ∃ J : C.F →ₐ[Ω] C₁.F,
    (∀ J' : C.F →ₐ[Ω] C₁.F, (J' : C.F →+* C₁.F).comp j = j₁.comp (a : Fk →+* Fk₁) ↔ J' = J) ∧
    CommutesWithGaloisLifts k C C₁ J ∧
    (∀ (D : B.HDiv k Fk) (D₁ : B.HDiv k Fk₁), ZarhinThetaJacobians.IsDivisorPullback₂ a D D₁ →
      ZarhinThetaJacobians.IsDivisorPullback₂ J (Finsupp.mapDomain e D) (Finsupp.mapDomain e₁ D₁)) ∧
    (∀ (D₁ : B.HDiv k Fk₁) (D : B.HDiv k Fk), ZarhinThetaJacobians.IsDivisorPushforward a D₁ D →
      ZarhinThetaJacobians.IsDivisorPushforward J (Finsupp.mapDomain e₁ D₁) (Finsupp.mapDomain e D)) ∧
    (Function.Bijective a → Function.Bijective J)

def FrobeniusTwistExistence : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel → ∀ i : ℕ,
  (∃ (C₁ : Cv k Ω) (j : C.F →ₐ[Ω] C₁.F), C₁.IsCurveModelWithThetaCharacteristic ∧ IsFrobeniusTwistMap k p i C C₁ j) ∧
  ∃ (C₁ : Cv k Ω) (j : C₁.F →ₐ[Ω] C.F), C₁.IsCurveModelWithThetaCharacteristic ∧ IsFrobeniusTwistMap k p i C₁ C j

def TwP : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel → ∀ (i : ℕ) (j : C.F →ₐ[Ω] C₁.F), IsFrobeniusTwistMap k p i C C₁ j →
  C₁.g = C.g ∧ Function.Bijective (und j) ∧
    (∀ W : C₁.CurvePlace₂, ZarhinThetaJacobians.IsDivisorPullback₂ j (C.pnt (und j W)) (p ^ i • C₁.pnt W)) ∧
    ∀ x : C₁.F, (∃ y ∈ C₁.FunctionSubfieldOver (k0 k k Ω), x = y ^ p ^ i) ↔ ∃ f ∈ C.FunctionSubfieldOver (k0 k k Ω), x = j f

def Pair0 : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv k Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 k k Ω) P →
  C.IsCurveModelWithThetaCharacteristic → Jac →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (ε : G → ℤ), ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
    IsAdmissibleClassFunction p Δ ρ ε →
  ∀ X : C.Dv, Cor k C P ρ ρ' ε X → ∃ (jj : ℕ) (X' : C.Dv),
  ∀ (C₁ : Cv k Ω) (Δ₁ : CoordinateDerivation₂ C₁) (ι₁ : C'.F →ₐ[Ω] C₁.F) (P₁ : C₁.CurvePlace₂) (ρ₁ : G →* (C₁.F ≃ₐ[Ω] C₁.F)),
    C₁.IsCurveModel → IsFrobeniusTwistMap k p jj C' C₁ ι₁ →
    und ι₁ P₁ = P → (∀ (g : G) (f : C'.F), ρ₁ g (ι₁ f) = ι₁ (ρ' g f)) →
    Cor k C P₁ ρ ρ₁ ε X' ∧
      ∀ (X'' : C.Dv) (B : Δ₁.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0), X'' - X' ∈ PadicSections.B.Prin Ω C.F → IsPointFieldDegreeZeroDivisor k C P₁ X'' →
        IsBackwardDifferentialMap k p Δ Δ₁ P₁ X'' B → B ≠ 0

def AlgebraicBaseChangeStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i →
  T.IsThetaVariety p k C.g →
  ∀ (π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (X : C.Dv) (hX : IsPointFieldDegreeZeroDivisor k C P X) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (a : T.M)
    (f : C.F) (D : C'.Dv) (f' : C'.F),
    Mor k C' T π → π P = ZarhinThetaJacobians.cl T (i.symm ⟨X, hX.2⟩) → IsForwardDifferentialMap k Δ Δ' P X A →
    B.IsDivOf Ω C.F f (p • (i a : C.Dv)) → HasThetaPullbackDatum C' T π a D → B.IsDivOf Ω C'.F f' (p • D) →
    ∀ h : Δ.FormsWithBoundedPoles 0, (h : C.F) = Δ.dl f → ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F) = Δ'.dl f'

def AlgebraicBaseChangeAuxiliaryA : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv k Ω, C'.IsCurveModel → ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 k k Ω) P →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ),
    ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → IsAdmissibleClassFunction p Δ ρ ε →
  ∀ (T : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T Φ d η i → T.IsThetaVariety p k C.g →
  ∀ (π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (X : C.Dv) (hX : X ∈ B.DegreeZeroDivisors Ω C.F),
    Mor k C' T π → π P = ZarhinThetaJacobians.cl T (i.symm ⟨X, hX⟩) → IsPointFieldDivisorDatum k C P ρ ε X →
    ∃ (a : T.M) (e : ℕ) (D : C'.Dv), p ^ e • a ∈ T.Λ ∧ HasThetaPullbackDatum C' T π a D ∧ D ∉ B.Prin Ω C'.F

def CurveAutomorphismBaseChange : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → C.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i →
  T.IsThetaVariety p k C.g →
  ∀ γ ∈ RationalAutomorphisms k C, ∀ (γM γM' : T.M → T.M) (uJ uJ' : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T),
    (∀ X, (i (γM X) : C.Dv) = B.HDiv.push (ka γ) (i X : C.Dv)) →
    (∀ X, (i (γM' X) : C.Dv) = B.HDiv.push (ka γ⁻¹) (i X : C.Dv)) →
    (∀ X, uJ (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T (γM X)) → (∀ X, uJ' (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T (γM' X)) →
    ZarhinThetaJacobians.IsHeightPairingAdjoint k uJ uJ' ∧ (∀ (n : ℕ) (A A' : T.M), A ∈ T.TorsionPreimageSubgroup n → A' ∈ T.TorsionPreimageSubgroup n → T.ee n (γM A) (γM A') = T.ee n A A') ∧
    ∀ (C₁ : Cv K Ω) (π : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D : C₁.Dv),
      HasThetaPullbackDatum C₁ T π a D → HasThetaPullbackDatum C₁ T (uJ ∘ π) (γM a) D

def AlgebraicBaseChangeAuxiliaryB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (T₀ : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T₀ Φ d η i →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∀ (P : C.CurvePlace₂) (y : T.M), C.IsGenericPointOver (k0 K k Ω) P → T.fl y ≤ C.ptF (k0 K k Ω) P →
    ∃! π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π ∧ π P = ZarhinThetaJacobians.cl T y) ∧
  ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π → ∃ u ∈ ZarhinThetaJacobians.Hom k T₀ T,
    ∀ X : T₀.M, u (ZarhinThetaJacobians.cl T₀ X) = (i X : C.Dv).sum fun V n => n • π V

def AlgebraicBaseChangeAuxiliaryC : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  2 ≤ C.g → ∀ (L' : IntermediateField K Ω) (Q : C.CurvePlace₂), IsAlgClosedFiniteTrdeg L' → C'.IsGenericPointOver L' P → C.IsGenericPointOver L' Q →
    (∀ a ∈ C.ptF L' Q, ∃ e : ℕ, a ^ p ^ e ∈ C'.ptF L' P) →
    ∀ a ∈ C.ptF (k0 K k Ω) Q, IsAlgebraic (C'.ptF (k0 K k Ω) P) a

end PadicSections.G.Mv
