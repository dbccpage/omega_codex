import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

structure Cv (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] where
  F : Type
  [fld : Field F]
  [alg : Algebra Ω F]
  [algK : Algebra K F]
  [tow : IsScalarTower K Ω F]
  F₀ : Subfield F
  g : ℕ
  inf : B.HPlace Ω F
  κ : B.HDiv Ω F
  lift : (Ω ≃ₐ[K] Ω) → B.ConstantPreservingAut₃ Ω F

attribute [instance] Cv.fld Cv.alg Cv.algK Cv.tow

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

abbrev CurvePlace₂ : Type := B.HPlace Ω C.F

abbrev Dv : Type := B.HDiv Ω C.F

def ℓ (D : C.Dv) : ℕ := Module.finrank Ω (B.LSp D)

def FunctionSubfieldOver (L : IntermediateField K Ω) : Subfield C.F :=
  Subfield.closure ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' (L : Set Ω))

def IsRationalPointOver (L : IntermediateField K Ω) (V : C.CurvePlace₂) : Prop :=
  (∃ t ∈ C.FunctionSubfieldOver L, B.IsUnif V t) ∧
    ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → ∃ a ∈ L, V.1.valuation (f - algebraMap Ω C.F a) < 1

def nInf (N : ℤ) : C.Dv := N • Finsupp.single C.inf 1

def IsCurveModel : Prop :=
  B.IsFunField Ω C.F ∧ B.IsGenus Ω C.F C.g ∧ 1 ≤ C.g ∧ (∀ c : K, algebraMap K C.F c ∈ C.F₀) ∧
    C.FunctionSubfieldOver ⊤ = ⊤ ∧
    (∀ (n : ℕ) (x : Fin n → C.F), (∀ i, x i ∈ C.F₀) → LinearIndependent K x → LinearIndependent Ω x) ∧
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ a : Ω, (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F (σ a)) ∧
      ∀ f ∈ C.F₀, (C.lift σ).σ f = f) ∧
    C.IsRationalPointOver ⊥ C.inf ∧ (∀ V ∈ C.κ.support, C.IsRationalPointOver ⊥ V) ∧ C.κ.deg = (C.g : ℤ) - 1 ∧
    ∀ N : ℕ, B.LSp (C.nInf N) = Submodule.span Ω ((B.LSp (C.nInf N) : Set C.F) ∩ C.F₀)

def IsCurveModelWithThetaCharacteristic : Prop := C.IsCurveModel ∧ C.ℓ (2 • C.κ) = C.g

def IsExp (V : C.CurvePlace₂) (t f : C.F) (a : ℤ → Ω) : Prop :=
  ∃ M : ℤ, (∀ i, M < i → a i = 0) ∧ ∀ N : ℕ,
    V.1.valuation (f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω C.F (a i) * t ^ (-i)) ≤
      V.1.valuation t ^ ((N : ℤ) + 1)

def cf (V : C.CurvePlace₂) (t : C.F) (j : ℤ) (f : C.F) : Ω :=
  if h : ∃ a, C.IsExp V t f a then Classical.choose h j else 0

def I (D D' : C.Dv) : Type := {x : C.CurvePlace₂ × ℤ // D x.1 < x.2 ∧ x.2 ≤ D' x.1}

structure Frm where
  t : C.CurvePlace₂ → C.F
  ht : ∀ V, B.IsUnif V (t V)
  lt : C.CurvePlace₂ → C.CurvePlace₂ → Prop
  strictTotalOrder : IsStrictTotalOrder C.CurvePlace₂ lt
  D₀ : C.Dv
  hdeg : D₀.deg = (C.g : ℤ) - 1
  hℓ : C.ℓ D₀ = 0

variable {C}

def Frm.lex (Φ : C.Frm) (x y : C.CurvePlace₂ × ℤ) : Prop := Φ.lt x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

def Frm.Mono (Φ : C.Frm) {n : ℕ} (e : Fin n → C.CurvePlace₂ × ℤ) : Prop := ∀ i i', i < i' → Φ.lex (e i) (e i')

def Frm.mat (Φ : C.Frm) {n : ℕ} (e : Fin n → C.CurvePlace₂ × ℤ) (f : Fin n → C.F) : Matrix (Fin n) (Fin n) Ω :=
  Matrix.of fun i j => C.cf (e i).1 (Φ.t (e i).1) (e i).2 (f j)

def IsThetaDeterminant (Φ : C.Frm) (d : C.Dv → Ω) : Prop :=
  ∀ (D E : C.Dv) (n : ℕ) (f : Module.Basis (Fin n) Ω (B.LSp (2 • E))) (e : Fin n ≃ C.I D (2 • E))
    (e₀ : Fin n ≃ C.I Φ.D₀ (2 • E)), Φ.Mono (fun i => (e i).1) → Φ.Mono (fun i => (e₀ i).1) →
    D.deg = (C.g : ℤ) - 1 → D ≤ 2 • E → Φ.D₀ ≤ 2 • E → (C.g : ℤ) ≤ E.deg →
    (Φ.mat (fun i => (e i).1) fun j => (f j : C.F)).det =
      d D * (Φ.mat (fun i => (e₀ i).1) fun j => (f j : C.F)).det

variable (C)

def lead (Φ : C.Frm) (V : C.CurvePlace₂) (Df : C.Dv) (f : C.F) : Ω := C.cf V (Φ.t V) (-(Df V)) f


def vl (V : C.CurvePlace₂) (f : C.F) : Ω :=
  if h : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1 then Classical.choose h else 0

def rX (X : C.Dv) : ℕ := sInf {r : ℕ | C.ℓ (X + C.nInf r) ≠ 0}

def RiemannRochProductSpace (X : C.Dv) : Submodule Ω C.F :=
  B.LSp (X + C.nInf (C.rX X)) * B.LSp (C.nInf (3 * (C.g : ℤ) - C.rX X) - X)

def RationalRiemannRochSpan (L : IntermediateField K Ω) : Set C.F :=
  {x | ∃ (n : ℕ) (a : Fin n → Ω) (b : Fin n → C.F), (∀ i, a i ∈ L) ∧
    (∀ i, b i ∈ C.F₀ ∧ b i ∈ B.LSp (C.nInf (3 * C.g))) ∧ x = ∑ i, a i • b i}

def fl (X : C.Dv) : IntermediateField K Ω :=
  sInf {L | C.RiemannRochProductSpace X = Submodule.span Ω ((C.RiemannRochProductSpace X : Set C.F) ∩ C.RationalRiemannRochSpan L)}


def IsCurveReductionAlong (L0 : IntermediateField K Ω) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) : Prop :=
  u.comap (algebraMap Ω C.F) = s.w ∧ IsLocalHom rd ∧
    (∀ (a : Ω) (h : a ∈ s.w), ∃ h' : algebraMap Ω C.F a ∈ u,
      rd ⟨_, h'⟩ = algebraMap Ω C.F (s.ρ ⟨a, h⟩)) ∧
    (∀ f ∈ C.FunctionSubfieldOver L0, ∃ h : f ∈ u, rd ⟨f, h⟩ = f) ∧
    (∀ f : C.F, ∃ a : Ω, u.valuation f = u.valuation (algebraMap Ω C.F a)) ∧
    (∀ (x : C.CurvePlace₂), ∀ f ∈ C.FunctionSubfieldOver L0, f ∈ (rp x).1 → f ∈ x.1 ∧ C.vl x f ∈ s.w) ∧
    (∀ (f : u) (Df Drf : C.Dv), rd f ≠ 0 → B.IsDivOf Ω C.F (f : C.F) Df →
      B.IsDivOf Ω C.F (rd f) Drf → Drf = Finsupp.mapDomain rp Df) ∧
    (∀ (f : u) (y : C.CurvePlace₂), (∀ x, rp x = y → (f : C.F) ∈ x.1) →
      rd f ∈ y.1 ∧ ∀ x, rp x = y → s.SpecializesTo₂ (C.vl x f) (C.vl y (rd f))) ∧
    ∀ U : Submodule Ω C.F, FiniteDimensional Ω U → ∃ (n : ℕ) (b : Fin n → u),
      Submodule.span Ω (Set.range fun i => (b i : C.F)) = U ∧
        LinearIndependent Ω (fun i => (b i : C.F)) ∧ LinearIndependent Ω (fun i => rd (b i))

end Cv


def J0 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ Φ : C.Frm, ∃ d : C.Dv → Ω, Cv.IsThetaDeterminant Φ d ∧
    ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 → (d D = 0 ↔ C.ℓ D ≠ 0)

def CurveWithFormFirstStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (Φ Φ' : C.Frm) (d d' : C.Dv → Ω), Cv.IsThetaDeterminant Φ d → Cv.IsThetaDeterminant Φ' d' →
    ∃ Q : C.Dv → Ωˣ, IsQuadraticUnitsFunction Q ∧ ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 → d' D = Q D * d D

def CurveWithFormSecondStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (L : IntermediateField K Ω) (D : C.Dv), Cv.IsThetaDeterminant Φ d →
    D.deg = (C.g : ℤ) - 1 → (∀ V ∈ D.support ∪ Φ.D₀.support, C.IsRationalPointOver L V ∧ Φ.t V ∈ C.FunctionSubfieldOver L) →
    Φ.t C.inf ∈ C.FunctionSubfieldOver L → d D ∈ L

def J1 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω), Cv.IsThetaDeterminant Φ d →
    ∃ (β : C.Dv →+ C.Dv →+ ZMod 2) (ε : ℤˣ),
      (∀ X Y : C.Dv, X ∈ B.DegreeZeroDivisors Ω C.F → Y ∈ B.DegreeZeroDivisors Ω C.F → Disjoint X.support Y.support →
        β Y X = β X Y) ∧
      ∀ (f : C.F) (Df : C.Dv), f ≠ 0 → B.IsDivOf Ω C.F f Df → ∃ a : Ω, a ≠ 0 ∧
        ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 →
          d (D - Df) = a * (∏ V ∈ D.support, C.lead Φ V Df f ^ D V) ^ (ε : ℤ) *
            (-1 : Ω) ^ (β Df D).val * d D

def CurveWithFormThirdStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω), Cv.IsThetaDeterminant Φ d →
    ∀ (D' : C.Dv) (f : Module.Basis (Fin C.g) Ω (B.LSp D')), D'.deg = 2 * (C.g : ℤ) - 1 →
      ∃ a : Ω, a ≠ 0 ∧ ∀ P : Fin C.g → C.CurvePlace₂, (∀ i i', i < i' → Φ.lt (P i) (P i')) →
        (∀ j, P j ∉ D'.support) →
        d (D' - ∑ j, Finsupp.single (P j) 1) =
          a * (∏ j, (-1 : Ω) ^ (∑ W ∈ D'.support with Φ.lt W (P j), D' W)) *
            (Matrix.of fun j a' => C.vl (P j) (f a' : C.F)).det

def J3 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω), Cv.IsThetaDeterminant Φ d →
    ∃ Q : ↥(B.DegreeZeroDivisors Ω C.F) → Ωˣ, IsQuadraticUnitsFunction Q ∧ ∀ X : ↥(B.DegreeZeroDivisors Ω C.F),
      d (C.κ - (X : C.Dv)) = Q X * d (C.κ + (X : C.Dv))

def Mv : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (𝒳 : Finset C.Dv) (bad : Finset C.CurvePlace₂) (Nn : Finset ℤ), (∀ X ∈ 𝒳, X ∈ B.DegreeZeroDivisors Ω C.F) →
    (∀ n ∈ Nn, ¬ (p : ℤ) ∣ n) →
    ∃ P : Fin C.g → C.CurvePlace₂, Function.Injective P ∧ (∀ j, C.IsRationalPointOver (k0 K k Ω) (P j) ∧ P j ∉ bad) ∧
      ∀ X ∈ 𝒳, C.ℓ (X + ∑ j, Finsupp.single (P j) 1) = 1 ∧
        (∃ (Q : Fin C.g → C.CurvePlace₂) (f : C.F), Function.Injective Q ∧
          (∀ j, Q j ∉ bad ∧ (X ∉ B.Prin Ω C.F → Q j ∉ Set.range P)) ∧ f ≠ 0 ∧
          B.IsDivOf Ω C.F f (∑ j, Finsupp.single (Q j) 1 - (X + ∑ j, Finsupp.single (P j) 1))) ∧
        ∀ n ∈ Nn, C.ℓ (C.κ + X + n • (∑ j, Finsupp.single (P j) 1 - C.nInf C.g)) = 0

def RationalSpanStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (D : C.Dv), (∀ V ∈ D.support, C.IsRationalPointOver L V) →
    B.LSp D = Submodule.span Ω ((B.LSp D : Set C.F) ∩ C.FunctionSubfieldOver L) ∧
    (∀ (V : C.CurvePlace₂) (t f : C.F) (j : ℤ), C.IsRationalPointOver L V → t ∈ C.FunctionSubfieldOver L → B.IsUnif V t → f ∈ C.FunctionSubfieldOver L →
      C.cf V t j f ∈ L) ∧
    (D ∈ B.DegreeZeroDivisors Ω C.F → C.fl D ≤ L)

def CurveWithFormFourthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (X : C.Dv), IsSepClosed L → X ∈ B.DegreeZeroDivisors Ω C.F → C.fl X ≤ L →
    ∃ y ∈ B.Prin Ω C.F, ∀ V ∈ (X + y).support, C.IsRationalPointOver L V

def CurveWithFormFifthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) →
    ∃ (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂), C.IsCurveReductionAlong (k0 K k Ω) s u rd rp

def JacobianTwelfthClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (m : ℕ) (X : C.Dv), IsAlgClosedFiniteTrdeg L → ¬ p ∣ m → X ∈ B.DegreeZeroDivisors Ω C.F →
    C.fl (m • X) ≤ L → C.fl X ≤ L


def CurveWithFormSecondClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (V : C.CurvePlace₂) (t : C.F), B.IsUnif V t →
    (∀ f : C.F, ∃! a : ℤ → Ω, C.IsExp V t f a) ∧
    (∀ (j : ℤ) (b : Ω) (f f' : C.F), C.cf V t j (b • f + f') = b * C.cf V t j f + C.cf V t j f') ∧
    (∀ (f : C.F) (N : ℤ), (V.1.valuation f ≤ V.1.valuation t ^ (-N) ↔ ∀ j, N < j → C.cf V t j f = 0)) ∧
    ∀ f ∈ V.1, C.vl V f = C.cf V t 0 f

def CurveWithFormSixthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (X : C.Dv), X ∈ B.DegreeZeroDivisors Ω C.F →
    (C.fl X).FG ∧ (C.fl X ≤ L ↔ C.RiemannRochProductSpace X = Submodule.span Ω ((C.RiemannRochProductSpace X : Set C.F) ∩ C.RationalRiemannRochSpan L))

end PadicSections.G.ThetaVarieties
