import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

def pnt (V : C.CurvePlace₂) : C.Dv := Finsupp.single V 1

def IsSpannedOverSubfield (L : IntermediateField K Ω) (U : Submodule Ω C.F) : Prop :=
  U = Submodule.span Ω ((U : Set C.F) ∩ C.FunctionSubfieldOver L)

end Cv

def PlaceDivisorFirstStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
    (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0

def PlaceDivisorTowerClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  (∀ V : C.CurvePlace₂, ∃ t ∈ C.F₀, t ∈ V.1 ∧ B.IsUnif V (t - algebraMap Ω C.F (C.vl V t))) ∧
    (∀ V W : C.CurvePlace₂, (∀ f ∈ C.F₀, f ∈ W.1 → f ∈ V.1 ∧ C.vl V f = C.vl W f) → V = W) ∧
    (∀ V W : C.CurvePlace₂, C.pnt V - C.pnt W ∈ B.Prin Ω C.F → V = W) ∧
    ∀ (V : C.CurvePlace₂), ∀ h ∈ V.1, ∃ b c : C.F,
      b ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)) ∧
      c ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)) ∧ C.vl V c = 1 ∧ h * c = b

def PlaceDivisorSecondStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (V : C.CurvePlace₂), C.IsRationalPointOver L V ↔ ∀ f ∈ C.F₀, f ∈ V.1 → C.vl V f ∈ L

def PlaceDivisorThirdStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  (∀ X : C.Dv, C.gs 1 X = X) ∧ (∀ (σ τ : Ω ≃ₐ[K] Ω) (X : C.Dv), C.gs (σ * τ) X = C.gs σ (C.gs τ X)) ∧
    ∀ σ : Ω ≃ₐ[K] Ω,
      (∀ X : C.Dv, (C.gs σ X).deg = X.deg ∧ C.ℓ (C.gs σ X) = C.ℓ X ∧
        ∀ f : C.F, f ∈ B.LSp X ↔ (C.lift σ).σ f ∈ B.LSp (C.gs σ X)) ∧
      (∀ (V : C.CurvePlace₂) (t : C.F) (j : ℤ) (f : C.F), B.IsUnif V t →
        B.IsUnif (C.gp σ V) ((C.lift σ).σ t) ∧
          C.cf (C.gp σ V) ((C.lift σ).σ t) j ((C.lift σ).σ f) = σ (C.cf V t j f)) ∧
      ∀ (L : IntermediateField K Ω) (V : C.CurvePlace₂), C.IsRationalPointOver L V → (∀ c ∈ L, σ c = c) → C.gp σ V = V

def PlaceDivisorFourthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (V : C.CurvePlace₂) (t f f' : C.F) (m m' : ℤ), B.IsUnif V t → V.1.valuation f ≤ V.1.valuation t ^ (-m) →
    V.1.valuation f' ≤ V.1.valuation t ^ (-m') →
    C.cf V t (m + m') (f * f') = C.cf V t m f * C.cf V t m' f' ∧ C.cf V t m f = C.vl V (f * t ^ m)

def Rb : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (D₁ D₂ : C.Dv) (n : ℕ) (h : Fin n → C.F),
    (∀ i, h i ∈ C.FunctionSubfieldOver L ∧ h i ∈ B.LSp D₂) → (∀ V : C.CurvePlace₂, ∃ i, h i ∉ B.LSp (D₂ - C.pnt V)) →
    C.IsSpannedOverSubfield L (B.LSp D₁) → C.IsSpannedOverSubfield L (B.LSp (D₁ - D₂))

def PlaceDivisorFifthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ L : IntermediateField K Ω, ∃ G : AddSubgroup C.Dv,
    (∀ D : C.Dv, D ∈ G ↔ ∀ N : ℤ, C.IsSpannedOverSubfield L (B.LSp (D + C.nInf N))) ∧
    (∀ V : C.CurvePlace₂, C.IsRationalPointOver L V → C.pnt V ∈ G) ∧
    ∀ X ∈ B.DegreeZeroDivisors Ω C.F, (C.fl X ≤ L ↔ ∃ y ∈ B.Prin Ω C.F, X + y ∈ G) ∧
      (C.fl X ≤ L → ∀ E : C.Dv, 0 ≤ E → E - C.nInf (C.rX X) - X ∈ B.Prin Ω C.F → E ∈ G)

def SubspaceFieldOfDefinition : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (n : ℕ) (U : Submodule Ω (Fin n → Ω)),
    ∃ S : Finset Ω,
      (∀ L : IntermediateField K Ω,
        U = Submodule.span Ω {x | x ∈ U ∧ ∀ i, x i ∈ L} ↔ (S : Set Ω) ⊆ (L : Set Ω)) ∧
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ x ∈ U, (fun i => σ (x i)) ∈ U) → ∀ a ∈ S, σ a = a

def GenericValuesStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ L : IntermediateField K Ω,
    (Algebra.trdeg K L < Cardinal.aleph0 → ∃ P : C.CurvePlace₂, C.IsGenericPointOver L P) ∧
    ∀ P : C.CurvePlace₂, (C.IsGenericPointOver L P ↔ ∀ f ∈ C.FunctionSubfieldOver L, f ∈ P.1) ∧
      (C.IsGenericPointOver L P → ∀ a ∈ C.ptF L P,
        (∃! f : C.F, f ∈ C.FunctionSubfieldOver L ∧ C.vl P f = a) ∧ (IsAlgebraic L a → a ∈ L)) ∧
      (¬ C.IsGenericPointOver L P → ∀ a ∈ C.ptF L P, IsAlgebraic L a) ∧
      ∀ t ∈ C.FunctionSubfieldOver L, t ∈ P.1 → t ∉ Set.range (algebraMap Ω C.F) →
        (C.IsGenericPointOver L P ↔ Transcendental L (C.vl P t)) ∧
          ∀ a ∈ C.ptF L P, IsAlgebraic (IntermediateField.adjoin L {C.vl P t}) a

def PlaceDivisorSixthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (𝒟 : Finset C.Dv) (bad : Finset C.CurvePlace₂), ∃ Q : ℕ → C.CurvePlace₂, Function.Injective Q ∧
    (∀ i, C.IsRationalPointOver (k0 K k Ω) (Q i) ∧ Q i ∉ bad) ∧
    ∀ D ∈ 𝒟, ∀ j : ℕ, C.ℓ (D - ∑ i ∈ Finset.range j, C.pnt (Q i)) = C.ℓ D - j


namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def sg (Φ : C.Frm) (Z : C.Dv) (V : C.CurvePlace₂) : Ω :=
  (-1 : Ω) ^ (∑ W ∈ Z.support with Φ.lt W V, Z W)

def IsLeadingCoeffRepresentative (Φ : C.Frm) (d : C.Dv → Ω) (Z : C.Dv) (h : C.F) : Prop :=
  h ∈ B.LSp Z ∧ ∀ V : C.CurvePlace₂, d (Z - C.pnt V) = sg Φ Z V * C.cf V (Φ.t V) (Z V) h

variable (C)

def IsJacobianData (L0 : IntermediateField K Ω) (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) : Prop :=
  C.IsRationalFrame L0 Φ ∧ IsThetaDeterminant Φ d ∧ C.EvC d η ∧
    (∀ X, T.ϑ X = ((Additive.toMul (η (i X)) : Ωˣ) : Ω) * d (C.κ + (i X : C.Dv))) ∧
    (∀ X, X ∈ T.Λ ↔ (i X : C.Dv) ∈ B.Prin Ω C.F) ∧
    (∀ (σ : Ω ≃ₐ[K] Ω) X, (i (σ • X) : C.Dv) = C.gs σ (i X)) ∧
    (∀ X, T.fl X = C.fl (i X)) ∧
    ∀ s : Sp Ω, s.IsSpecializationOver L0 → ∃ (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      C.IsCurveReductionAlong L0 s u rd rp ∧ ∀ X, (i (T.red s X) : C.Dv) = Finsupp.mapDomain rp (i X : C.Dv)

end Cv

def PlaceDivisorSeventhStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω), Cv.IsThetaDeterminant Φ d → d Φ.D₀ = 1 ∧
    (∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 → (d D = 0 ↔ C.ℓ D ≠ 0)) ∧
    ∀ Z : C.Dv, Z.deg = (C.g : ℤ) → ∃ h : C.F, Cv.IsLeadingCoeffRepresentative Φ d Z h

def JhL : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (L : IntermediateField K Ω) (Z : C.Dv) (h : C.F),
    C.IsRationalFrame (k0 K k Ω) Φ → Cv.IsThetaDeterminant Φ d → IsAlgClosedFiniteTrdeg L → Z.deg = (C.g : ℤ) → (∀ V ∈ Z.support, C.IsRationalPointOver L V) →
    Cv.IsLeadingCoeffRepresentative Φ d Z h → h ∈ C.FunctionSubfieldOver L

def Cnn : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (r : C.CurvePlace₂ → C.CurvePlace₂) (Pr : C.Dv → Prop) (D₀ : C.Dv), D₀.deg = (C.g : ℤ) - 1 →
    (∀ V : C.CurvePlace₂, C.IsRationalPointOver (k0 K k Ω) V → r V = V) → C.ℓ (Finsupp.mapDomain r D₀) = 0 → Pr D₀ →
    (∀ (Z : C.Dv) (V V' : C.CurvePlace₂), Z.deg = (C.g : ℤ) →
      C.ℓ (Finsupp.mapDomain r (Z - C.pnt V)) = 0 → C.ℓ (Finsupp.mapDomain r (Z - C.pnt V')) = 0 →
      Pr (Z - C.pnt V) → Pr (Z - C.pnt V')) →
    ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 → C.ℓ (Finsupp.mapDomain r D) = 0 → Pr D

def PlaceDivisorEighthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω), Cv.IsThetaDeterminant Φ d → ∀ d' : C.Dv → Ω,
    (∀ Z : C.Dv, Z.deg = (C.g : ℤ) → ∃ h : C.F, Cv.IsLeadingCoeffRepresentative Φ d' Z h) →
    ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 → d' D = d' Φ.D₀ * d D

def Qb : Prop :=
  ∀ (ι Ω : Type) [Field Ω] (b : ι → ι → Ωˣ), (∀ V W, b V W = b W V) →
    ∃ Q : (ι →₀ ℤ) → Ωˣ, IsQuadraticUnitsFunction Q ∧
      ∀ (Z : ι →₀ ℤ) (V : ι), Q (Z - Finsupp.single V 1) * Z.prod (fun W n => b V W ^ n) = Q Z

def J2 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω), Cv.IsThetaDeterminant Φ d →
    ∃ (c : ↥(B.Prin Ω C.F) → Ωˣ) (χ : ↥(B.Prin Ω C.F) →+ ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ),
      (∀ (X : ↥(B.DegreeZeroDivisors Ω C.F)) (y : ↥(B.Prin Ω C.F)),
        d (C.κ + (X : C.Dv) + (y : C.Dv)) =
          ((c y : Ωˣ) : Ω) * ((Additive.toMul (χ y X) : Ωˣ) : Ω) * d (C.κ + (X : C.Dv))) ∧
      ∀ (f : C.F) (y : ↥(B.Prin Ω C.F)) (X : ↥(B.DegreeZeroDivisors Ω C.F)), f ≠ 0 → B.IsDivOf Ω C.F f y →
        ((Additive.toMul (χ y X) : Ωˣ) : Ω) =
          (X : C.Dv).prod fun V n => (C.lead Φ V y f * Cv.sg Φ (y : C.Dv) V) ^ n

def J4 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω), Cv.IsThetaDeterminant Φ d → ∀ σ : Ω ≃ₐ[K] Ω, ∃ Q : C.Dv → Ωˣ, IsQuadraticUnitsFunction Q ∧
    ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 → d (C.gs σ D) = (Q D : Ω) * σ (d D)

def J3c : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω), Cv.IsThetaDeterminant Φ d → ∃ (u : C.CurvePlace₂ → Ωˣ) (a : Ωˣ),
    ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 →
      d (2 • C.κ - D) * ((D.prod fun V n => u V ^ n : Ωˣ) : Ω) = (a : Ω) * d D

def J7c : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂), C.IsRationalFrame (k0 K k Ω) Φ → Cv.IsThetaDeterminant Φ d → s.IsSpecializationOver (k0 K k Ω) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → ∃ Q Q' : C.Dv → Ωˣ, IsQuadraticUnitsFunction Q ∧ IsQuadraticUnitsFunction Q' ∧
      ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 →
        s.SpecializesTo₂ (d D / (Q D : Ω)) (d (Finsupp.mapDomain rp D) / (Q' (Finsupp.mapDomain rp D) : Ω))

def J1v : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (L : IntermediateField K Ω) (n : ℕ) (A : T.M) (f : T.M → Ω)
    (e : C.CurvePlace₂ → T.M), C.IsJacobianData (k0 K k Ω) T Φ d η i → IsAlgClosedFiniteTrdeg L → 2 ≤ n → T.IsFixedOverSubfield L A → f ∈ T.Sec L n A →
    (∀ V : C.CurvePlace₂, (i (e V) : C.Dv) = C.pnt C.inf - C.pnt V) →
    ∀ Y : T.M, ∃ G ∈ B.LSp (n • (C.κ + (i Y : C.Dv) + C.pnt C.inf) + (i A : C.Dv)), ∀ V : C.CurvePlace₂,
      f (Y + e V) = ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) ^ n *
        Cv.sg Φ (n • (C.κ + (i Y : C.Dv) + C.pnt C.inf) + (i A : C.Dv)) V *
        C.cf V (Φ.t V) ((n • (C.κ + (i Y : C.Dv) + C.pnt C.inf) + (i A : C.Dv)) V) G

def PlaceDivisorNinthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    ∀ x : C.CurvePlace₂, ∀ t ∈ C.FunctionSubfieldOver (k0 K k Ω), t ∈ (rp x).1 →
      B.IsUnif (rp x) (t - algebraMap Ω C.F (C.vl (rp x) t)) →
      (B.IsUnif x (t - algebraMap Ω C.F (C.vl x t)) ∧
        ∀ x' : C.CurvePlace₂, rp x' = rp x → C.vl x' t = C.vl x t → x' = x) ∧
      ∀ f : u, (∀ x' : C.CurvePlace₂, rp x' = rp x → x' ≠ x → (f : C.F) ∈ x'.1) → ∀ j : ℤ,
        s.SpecializesTo₂ (C.cf x (t - algebraMap Ω C.F (C.vl x t)) j f)
          (C.cf (rp x) (t - algebraMap Ω C.F (C.vl (rp x) t)) j (rd f))

def J8L : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    (∀ y ∈ B.Prin Ω C.F, Finsupp.mapDomain rp y ∈ B.Prin Ω C.F) ∧
      (∀ D : C.Dv, C.ℓ D ≤ C.ℓ (Finsupp.mapDomain rp D)) ∧
      ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → s.IsSpecializationOver L → ∀ f ∈ C.FunctionSubfieldOver L, ∀ x : C.CurvePlace₂,
        (f ∈ (rp x).1 ↔ f ∈ x.1 ∧ C.vl x f ∈ s.w) ∧ (f ∈ (rp x).1 → s.SpecializesTo₂ (C.vl x f) (C.vl (rp x) f))

def PlaceDivisorTenthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
  ∀ L : IntermediateField K Ω, Algebra.trdeg K L < Cardinal.aleph0 → ∀ φ : L →ₐ[K] Ω,
    ∃ σ : Ω ≃ₐ[K] Ω, ∀ a : L, σ a = φ a

def PlaceDivisorEleventhStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (P : C.CurvePlace₂), k0 K k Ω ≤ L → C.IsGenericPointOver L P →
    (∀ (s₀ : Sp Ω) (Q : C.CurvePlace₂), s₀.IsSpecializationOver (k0 K k Ω) → ∃ s : Sp Ω, (∀ a ∈ L, ∀ b, s₀.SpecializesTo₂ a b → s.SpecializesTo₂ a b) ∧
      ∀ (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
        C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → rp P = Q) ∧
    ∀ (σ₀ : Ω ≃ₐ[K] Ω) (Q : C.CurvePlace₂), Algebra.trdeg K L < Cardinal.aleph0 →
      C.IsGenericPointOver (L.map σ₀.toAlgHom) Q → ∃ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ L, σ a = σ₀ a) ∧ C.gp σ P = Q

def PlaceDivisorTwelfthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (X : C.Dv), IsAlgClosedFiniteTrdeg L → X ∈ B.DegreeZeroDivisors Ω C.F → C.fl X ≤ L →
    ∃ y ∈ B.Prin Ω C.F, ∀ V ∈ (X + y).support, C.IsRationalPointOver L V

def PlaceDivisorThirteenthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
  ∀ (L L₀ : IntermediateField K Ω) (r : ℕ) (t : Fin r → Ω) (S : Finset Ω), IsAlgClosedFiniteTrdeg L → L₀ ≤ L →
    (L₀ : Set Ω).Infinite → AlgebraicIndependent L t → (0 : Ω) ∉ S →
    ∃ s : Sp Ω, s.IsSpecializationOver L ∧ (∀ j, ∃ c ∈ L₀, s.SpecializesTo₂ (t j) c) ∧ (∀ a ∈ S, ∃ b ≠ 0, s.SpecializesTo₂ a b) ∧
      ∀ a b, s.SpecializesTo₂ a b → b ∈ L

def PlaceDivisorFourteenthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (𝒳 : Finset C.Dv) (Nn : Finset ℤ), (∀ X ∈ 𝒳, X ∈ B.DegreeZeroDivisors Ω C.F) → (∀ n ∈ Nn, ¬ (p : ℤ) ∣ n) →
    ∃ A ∈ B.DegreeZeroDivisors Ω C.F, (∀ V ∈ A.support, C.IsRationalPointOver (k0 K k Ω) V) ∧
      ∀ X ∈ 𝒳, ∀ n ∈ Nn, C.ℓ (C.κ + X + n • A) = 0

def PlaceDivisorFifteenthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L L' L'' : IntermediateField K Ω) (P : Fin C.g → C.CurvePlace₂) (X : C.Dv), IsAlgClosedFiniteTrdeg L' → L ≤ L' →
    C.IsIndependentGenericPoints L' P → IsSepClosed L'' → L ≤ L'' → (∀ j, C.IsRationalPointOver L'' (P j)) → X ∈ B.DegreeZeroDivisors Ω C.F →
    C.fl X ≤ L → ∃ y ∈ B.Prin Ω C.F, ∀ V ∈ (X + y).support, C.IsRationalPointOver L'' V

def JacOf : Prop :=
  C0 → CurveWithFormSecondClause → PlaceDivisorTowerClause → PlaceDivisorSecondStatement → PlaceDivisorThirdStatement → GenericValuesStatement → Fr → GaloisActionFirstClause → J0 → J2 → J4 → GaloisActionSecondClause → CurveWithFormSecondStatement → J5 → PlaceDivisorTwelfthStatement → J6 → J6c → CurveWithFormFifthStatement → J8 →
    J8L → J7a → J7b → J9 → JacobianTenthClause → PlaceDivisorFourteenthStatement → JacobianTwelfthClause → JacobianThirteenthClause → Jac

def FunctionFieldBaseExtension : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (g : ℕ), B.IsFunField k Fk → B.IsGenus k Fk g → 1 ≤ g →
  ∀ (v₀ : B.HPlace k Fk) (κ₀ : B.HDiv k Fk), κ₀.deg = (g : ℤ) - 1 →
    ∃ (C : Cv k Ω) (j : Fk →ₐ[k] C.F) (e : B.HPlace k Fk → C.CurvePlace₂),
      C.IsCurveModel ∧ C.g = g ∧ C.F₀ = j.fieldRange.toSubfield ∧ C.inf = e v₀ ∧
      C.κ = Finsupp.mapDomain e κ₀ ∧ (∀ v V, V = e v ↔ V.1.comap j.toRingHom = v.1) ∧
      (∀ V, C.IsRationalPointOver ⊥ V ↔ V ∈ Set.range e) ∧ (∀ v t, B.IsUnif v t → B.IsUnif (e v) (j t)) ∧
      ∀ D : B.HDiv k Fk, B.LSp (Finsupp.mapDomain e D) = Submodule.span Ω (j '' (B.LSp D : Set Fk))

def PlaceDivisorFunctionFieldClause : Prop :=
  ∀ (p : ℕ) (k Fk : Type) [Field k] [Field Fk] [Algebra k Fk] (g : ℕ), p.Prime → IsAlgClosed k →
    CharP k p → B.IsFunField k Fk →
    B.IsGenus k Fk g → ∃ κ₀ : B.HDiv k Fk, κ₀.deg = (g : ℤ) - 1 ∧
      Module.finrank k (B.LSp (2 • κ₀)) = g

def Mem : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (K k Ω : Type) (_ : Field K) (_ : Field k) (_ : Field Ω) (_ : Algebra K k)
    (_ : Algebra k Ω) (_ : Algebra K Ω) (_ : IsScalarTower K k Ω), IsUniversalDomain p K k Ω ∧
    ∃ T : ThetaVarietyData K Ω, T.IsThetaVariety p k 1

def G1x : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (k Fk : Type) (_ : Field k) (_ : Field Fk) (_ : Algebra k Fk),
    IsAlgClosed k ∧ CharP k p ∧ B.IsFunField k Fk ∧ B.IsGenus k Fk 1

def MemOf : Prop := FunctionFieldBaseExtension → Jac → G1x → Mem

end PadicSections.G.ThetaVarieties
