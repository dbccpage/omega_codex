import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section F

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def SL (p : ℕ) (L : Subfield k) : Prop := IsSepClosed L ∧ ∀ c : k, ∃ e : ℕ, c ^ p ^ e ∈ L

def iO (L : Subfield k) : Subfield Ω := L.map (algebraMap k Ω)

def iF (C : Cv k Ω) (L : Subfield k) : Subfield C.F := L.map (algebraMap k C.F)

def Lpw (p i : ℕ) (L : Subfield k) : Subfield k := Subfield.closure {x | ∃ c ∈ L, x = c ^ p ^ i}

def IsFormOver₂ (C : Cv k Ω) (L : Subfield k) (F₁ : Subfield C.F) : Prop :=
  iF C L ≤ F₁ ∧
  Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (F₁ : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) ∧
  (∀ (n : ℕ) (x : Fin n → C.F), (∀ i, x i ∈ F₁) →
    (∀ c : Fin n → k, (∀ i, c i ∈ L) → ∑ i, c i • x i = 0 → ∀ i, c i = 0) → LinearIndependent Ω x) ∧
  ∀ V : C.CurvePlace₂, C.IsRationalPointOver (k0 k k Ω) V → ∀ h ∈ C.FunctionSubfieldOver (k0 k k Ω), h ∈ V.1 →
    ∃ (n : ℕ) (c : Fin n → k) (f : Fin n → C.F), (∀ i, f i ∈ F₁ ∧ f i ∈ V.1) ∧ h = ∑ i, c i • f i

def IsKodairaSpencerMapAlongForm {C : Cv k Ω} (Δ : CoordinateDerivation₂ C) (L : Subfield k) (F₁ : Subfield C.F) (D : Ω → Ω) (ks : C.F → Ω) :
    Prop :=
  ∀ (δ : C.F → C.F) (ξ : C.CurvePlace₂ →₀ C.F), DerOn F₁ δ →
    (∀ b ∈ iO L, δ (algebraMap Ω C.F b) = algebraMap Ω C.F (D b)) →
    (∀ V : C.CurvePlace₂, ∀ f ∈ F₁, f ∈ V.1 → δ f - ξ V * Δ.dr f ∈ V.1) →
    ∀ q ∈ B.LSp (2 • Δ.K₀), Δ.pr ξ q = ks q

def MoC (C : Cv k Ω) : Prop :=
  ∀ J : Finset C.F,
    Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) →
    ∃ x ∈ J, ∃ y ∈ J, AlgebraicIndependent (⊥ : Subfield C.F) ![x, y]

def IsSeparableOverFinitelyGenerated (L : Subfield k) : Prop := ∃ s : Finset L, Algebra.IsSeparable (Subfield.closure (s : Set L)) L

def IsCharacterEigenvector {C₁ : Cv k Ω} {G : Type} [Group G] (ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)) (χ : G →* Ωˣ) (x : C₁.F) :
    Prop :=
  ∀ g : G, ρ g x = ((χ g : Ωˣ) : Ω) • x

def Cov (C C₁ : Cv k Ω) (j : C.F →ₐ[Ω] C₁.F) {G : Type} [Group G] (ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)) :
    Prop :=
  CommutesWithGaloisLifts k C C₁ j ∧ (∀ (W : C₁.CurvePlace₂) (τ : C.F), B.IsUnif (und j W) τ → B.IsUnif W (j τ)) ∧
    Function.Injective ρ ∧ (∀ g, ρ g ∈ RationalAutomorphisms k C₁) ∧ ∀ x : C₁.F, x ∈ j.range ↔ ∀ g, ρ g x = x

end F

section D

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (K) in
def Cv.dn (C : Cv k Ω) (F₁ : Subfield C.F) (v : C.CurvePlace₂) : Cv K Ω :=
  letI : Algebra K C.F := ((algebraMap Ω C.F).comp (algebraMap K Ω)).toAlgebra
  haveI : IsScalarTower K Ω C.F := IsScalarTower.of_algebraMap_eq' rfl
  { F := C.F
    F₀ := F₁
    g := C.g
    inf := v
    κ := ((C.g : ℤ) - 1) • C.pnt v
    lift := fun σ =>
      if h : ∀ c : k, σ (algebraMap k Ω c) = algebraMap k Ω c then
        C.lift { σ.toRingEquiv with commutes' := h }
      else ⟨RingEquiv.refl C.F, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩ }

end D

def CurveFormAuxiliaryA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω → IsSepClosed K →
  ∀ C : Cv k Ω, C.IsCurveModel → ∀ F₁ : Subfield C.F, IsFormOver₂ C (algebraMap K k).fieldRange F₁ →
  ∃ v : C.CurvePlace₂, (Cv.dn K C F₁ v).IsCurveModel ∧
    (∀ E : IntermediateField k Ω,
      (Cv.dn K C F₁ v).FunctionSubfieldOver (E.restrictScalars K) = C.FunctionSubfieldOver E ∧
      RationallySpannedDivisors (Cv.dn K C F₁ v) (E.restrictScalars K) = RationallySpannedDivisors C E ∧
      (∀ X ∈ B.DegreeZeroDivisors Ω C.F, (Cv.dn K C F₁ v).fl X ≤ E.restrictScalars K ↔ C.fl X ≤ E) ∧
      ∀ P : C.CurvePlace₂, ((Cv.dn K C F₁ v).ptF (E.restrictScalars K) P : Set Ω) = C.ptF E P ∧
        ((Cv.dn K C F₁ v).IsGenericPointOver (E.restrictScalars K) P ↔ C.IsGenericPointOver E P) ∧
        ((Cv.dn K C F₁ v).IsRationalPointOver (E.restrictScalars K) P ↔ C.IsRationalPointOver E P)) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      (Cv.dn K C F₁ v).IsCurveReductionAlong (k0 K k Ω) s u rd rp ↔ C.IsCurveReductionAlong (k0 k k Ω) s u rd rp

def KsE : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (L : Subfield k) (F₁ : Subfield C.F),
    SL p L → IsFormOver₂ C L F₁ →
  (∀ D : Ω → Ω, DerOn (iO L) D → ∃ ks : C.F → Ω, IsKodairaSpencerMapAlongForm Δ L F₁ D ks ∧
    (∀ q ∈ B.LSp (2 • Δ.K₀), ∀ q' ∈ B.LSp (2 • Δ.K₀), ∀ a : Ω, ks (a • q + q') = a * ks q + ks q') ∧
    ∀ q ∈ B.LSp (2 • Δ.K₀), q ∈ C.FunctionSubfieldOver (k0 k k Ω) → ks q ∈ k0 k k Ω) ∧
  ∀ c ∈ iO L, ∀ (D D' : Ω → Ω) (ks ks' ks'' : C.F → Ω),
    DerOn (iO L) D → DerOn (iO L) D' →
    IsKodairaSpencerMapAlongForm Δ L F₁ D ks → IsKodairaSpencerMapAlongForm Δ L F₁ D' ks' → IsKodairaSpencerMapAlongForm Δ L F₁ (fun a => c * D a + D' a) ks'' →
    ∀ q ∈ B.LSp (2 • Δ.K₀), ks'' q = c * ks q + ks' q

def PPk : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv k Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 k k Ω) P →
  C.IsCurveModelWithThetaCharacteristic → Jac →
  ∀ (L : Subfield k) (F₁ : Subfield C.F) (F₁' : Subfield C'.F), SL p L → IsFormOver₂ C L F₁ → IsFormOver₂ C' L F₁' →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (ε : G → ℤ), ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
    IsAdmissibleClassFunction p Δ ρ ε →
  ∀ X : C.Dv, Cor k C P ρ ρ' ε X →
    ∃ (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0), (A ≠ 0 ∨ B ≠ 0) ∧
      IsCartierCompatiblePair p Δ Δ' ρ ρ' ε A B ∧
      ∀ (D : Ω → Ω) (ks : C.F → Ω) (ks' : C'.F → Ω), DerOn (iO L) D →
        IsKodairaSpencerMapAlongForm Δ L F₁ D ks → IsKodairaSpencerMapAlongForm Δ' L F₁' D ks' →
        ∀ (h : Δ.FormsWithBoundedPoles 0) (η : Δ'.FormsWithBoundedPoles 0), ks' ((A h : C'.F) * η) = -ks ((h : C.F) * (B η : C.F))

def CurveDifferentialProperty : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv k Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 k k Ω) P →
  ∀ (L : Subfield k) (F₁ : Subfield C.F) (F₁' : Subfield C'.F), SL p L → IsFormOver₂ C L F₁ → IsFormOver₂ C' L F₁' →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (ε : G → ℤ), ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
    IsAdmissibleClassFunction p Δ ρ ε →
  ∀ (X : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
    Cor k C P ρ ρ' ε X → IsPointFieldDegreeZeroDivisor k C P X → IsForwardDifferentialMap k Δ Δ' P X A → IsBackwardDifferentialMap k p Δ Δ' P X B →
    IsCartierCompatiblePair p Δ Δ' ρ ρ' ε A B ∧
      ∀ (D : Ω → Ω) (ks : C.F → Ω) (ks' : C'.F → Ω), DerOn (iO L) D →
        IsKodairaSpencerMapAlongForm Δ L F₁ D ks → IsKodairaSpencerMapAlongForm Δ' L F₁' D ks' →
        ∀ (h : Δ.FormsWithBoundedPoles 0) (η : Δ'.FormsWithBoundedPoles 0), ks' ((A h : C'.F) * η) = -ks ((h : C.F) * (B η : C.F))

def Unt : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel → 2 ≤ C.g → ∀ (L : Subfield k) (F₁ : Subfield C.F),
    SL p L → IsSeparableOverFinitelyGenerated L → IsFormOver₂ C L F₁ → MoC C →
  ∃ i : ℕ, ∀ (C₁ : Cv k Ω) (j : C.F →ₐ[Ω] C₁.F) (Δ₁ : CoordinateDerivation₂ C₁), C₁.IsCurveModel → IsFrobeniusTwistMap k p i C C₁ j →
    ∃ (F₂ : Subfield C₁.F) (D : Ω → Ω) (ks : C₁.F → Ω), IsFormOver₂ C₁ L F₂ ∧ DerOn (iO L) D ∧
      IsKodairaSpencerMapAlongForm Δ₁ L F₂ D ks ∧ ∃ q ∈ B.LSp (2 • Δ₁.K₀), ks q ≠ 0

def U1 : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel → 2 ≤ C.g → ∀ (L : Subfield k) (F₁ : Subfield C.F), SL p L → IsSeparableOverFinitelyGenerated L →
    IsFormOver₂ C L F₁ →
    (∀ (Δ : CoordinateDerivation₂ C) (D : Ω → Ω) (ks : C.F → Ω), DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ L F₁ D ks →
      ∀ q ∈ B.LSp (2 • Δ.K₀), ks q = 0) →
    ∃ F' ≤ F₁, IsFormOver₂ C (Lpw p 1 L) F'

def CurveFormAuxiliaryB : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel → 2 ≤ C.g → ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
  ∀ F : ℕ → Subfield C.F, (∀ i, F (i + 1) ≤ F i) → (∀ i, IsFormOver₂ C (Lpw p i L) (F i)) → ¬ MoC C

def CurveFormOfPairProperty : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel → ∀ (L L' : Subfield k) (F₁ : Subfield C₁.F) (i : ℕ)
    (j : C.F →ₐ[Ω] C₁.F), SL p L → SL p L' → IsFormOver₂ C₁ L' F₁ → Lpw p i L' ≤ L → IsFrobeniusTwistMap k p i C C₁ j →
    ∃ F₂ : Subfield C.F, IsFormOver₂ C L F₂

def FmG : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  IsFormOver₂ (Cv.curveAlgebraicBaseChange k C) (separableClosure K k).toSubfield
    (C.FunctionSubfieldOver ((separableClosure K k).map (IsScalarTower.toAlgHom K k Ω)))

def Cst : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  (∀ L : Subfield k, SL p L → ¬ MoC C → ∃ F₁ : Subfield C.F, IsFormOver₂ C L F₁ ∧
    ∀ (Δ : CoordinateDerivation₂ C) (D : Ω → Ω), DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ L F₁ D 0) ∧
  ∀ (C₁ : Cv k Ω) (i : ℕ) (j : C.F →ₐ[Ω] C₁.F), C₁.IsCurveModel → IsFrobeniusTwistMap k p i C C₁ j → (MoC C ↔ MoC C₁)

def CoverDifferentialsFirstProperty : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (G : Type) [Group G] [Fintype G],
    ¬ p ∣ Fintype.card G → ∀ (j : C.F →ₐ[Ω] C₁.F) (ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)), Cov C C₁ j ρ →
  ∃ Δ₁ : CoordinateDerivation₂ C₁, Δ₁.t₀ = j Δ.t₀

def CoverDifferentialsSecondProperty : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (G : Type) [Group G] [Fintype G],
    ¬ p ∣ Fintype.card G → ∀ (j : C.F →ₐ[Ω] C₁.F) (ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)), Cov C C₁ j ρ →
  ∀ Δ₁ : CoordinateDerivation₂ C₁, Δ₁.t₀ = j Δ.t₀ →
  (∀ h : C.F, Δ₁.CartierOperator p (j h) = j (Δ.CartierOperator p h)) ∧ ZarhinThetaJacobians.IsDivisorPullback₂ j Δ.K₀ Δ₁.K₀ ∧
  ∀ χ : G →* Ωˣ, (∃ y ∈ C₁.FunctionSubfieldOver (k0 k k Ω), y ≠ 0 ∧ IsCharacterEigenvector ρ χ y) ∧
    ∀ (y : C₁.F) (Dy : C₁.Dv), y ≠ 0 → IsCharacterEigenvector ρ χ y → B.IsDivOf Ω C₁.F y Dy →
      (∃ D : C.Dv, ZarhinThetaJacobians.IsDivisorPullback₂ j D Dy) ∧
      ∀ D : C.Dv, ZarhinThetaJacobians.IsDivisorPullback₂ j D Dy → ∀ h : C₁.F, (h ∈ Δ₁.FormsWithBoundedPoles 0 ∧ IsCharacterEigenvector ρ χ h) ↔ ∃ h₀ ∈ Δ.FormsWithBoundedPoles D, h = y * j h₀

def CoverDifferentialsThirdProperty : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (G : Type) [Group G] [Fintype G],
    ¬ p ∣ Fintype.card G → ∀ (j : C.F →ₐ[Ω] C₁.F) (ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)), Cov C C₁ j ρ →
  ∀ Δ₁ : CoordinateDerivation₂ C₁, Δ₁.t₀ = j Δ.t₀ → (∀ g g' : G, g * g' = g' * g) →
  ∀ (L : Subfield k) (F₁ : Subfield C.F), SL p L → IsFormOver₂ C L F₁ →
  ∃ F₂ : Subfield C₁.F, IsFormOver₂ C₁ L F₂ ∧
    ∀ (D : Ω → Ω) (ks : C.F → Ω) (ks₁ : C₁.F → Ω), DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ L F₁ D ks →
      IsKodairaSpencerMapAlongForm Δ₁ L F₂ D ks₁ →
      (∀ q ∈ B.LSp (2 • Δ.K₀), ks₁ (j q) = Fintype.card G * ks q) ∧
      ∀ (g : G), ∀ q ∈ B.LSp (2 • Δ₁.K₀), ks₁ (ρ g q) = ks₁ q

end PadicSections.G.Mv
