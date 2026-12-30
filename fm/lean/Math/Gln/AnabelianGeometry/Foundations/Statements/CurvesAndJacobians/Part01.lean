import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

structure CoordinateDerivation₂ (C : Cv K Ω) where
  t₀ : C.F
  dr : Derivation Ω C.F C.F
  K₀ : C.Dv
  h₀ : t₀ ∈ C.F₀
  h₁ : dr t₀ = 1
  hK : ∀ (V : C.CurvePlace₂) (τ : C.F), B.IsUnif V τ → V.1.valuation (dr τ) = V.1.valuation τ ^ (-K₀ V)

def un (C : Cv K Ω) (V : C.CurvePlace₂) : C.F := if h : ∃ τ : C.F, B.IsUnif V τ then Classical.choose h else 0

def RationallySpannedDivisors (C : Cv K Ω) (L : IntermediateField K Ω) : Set C.Dv :=
  {D | ∀ N : ℤ, C.IsSpannedOverSubfield L (B.LSp (D + C.nInf N))}

def IsCongruentModAdeles (C : Cv K Ω) (D : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F) (f : C.F) : Prop :=
  ∀ (V : C.CurvePlace₂) (τ : C.F), B.IsUnif V τ → V.1.valuation (ξ V - f) ≤ V.1.valuation τ ^ (-D V)

namespace CoordinateDerivation₂

variable {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)

def FormsWithBoundedPoles (D : C.Dv) : Submodule Ω C.F := B.LSp (Δ.K₀ + D)

def rs (V : C.CurvePlace₂) (h : C.F) : Ω := C.cf V (un C V) 1 (h / Δ.dr (un C V))

def pr (ξ : C.CurvePlace₂ →₀ C.F) (h : C.F) : Ω := ξ.sum fun V x => Δ.rs V (x * h)

def dl (f : C.F) : C.F := Δ.dr f / f

def CartierOperator (p : ℕ) (h : C.F) : C.F :=
  if hh : ∃ h' : C.F, h' ^ p = -((⇑Δ.dr)^[p - 1] h) then Classical.choose hh else 0

end CoordinateDerivation₂

def DerivationStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → Nonempty (CoordinateDerivation₂ C)

def DerivationStatementTwo : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  (∀ f : C.F, Δ.dr f = 0 ↔ ∃ e : C.F, f = e ^ p) ∧
  (∀ τ : C.F, Δ.dr τ ≠ 0 → ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ)) ∧
  (∀ (V : C.CurvePlace₂) (τ : C.F) (j : ℤ) (f : C.F), B.IsUnif V τ →
    C.cf V τ (j + 1) (Δ.dr f / Δ.dr τ) = -(j : Ω) * C.cf V τ j f) ∧
  ∀ L : IntermediateField K Ω, Δ.K₀ ∈ RationallySpannedDivisors C L ∧ ∀ f ∈ C.FunctionSubfieldOver L, Δ.dr f ∈ C.FunctionSubfieldOver L

def CartierOperatorStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  (∀ h : C.F, Δ.CartierOperator p h ^ p = -((⇑Δ.dr)^[p - 1] h)) ∧
  ((∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h') ∧
    (∀ f h : C.F, Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h) ∧ Function.Surjective (Δ.CartierOperator p)) ∧
  (∀ h : C.F, Δ.CartierOperator p h = 0 ↔ ∃ f, h = Δ.dr f) ∧
  (∀ h : C.F, Δ.CartierOperator p h = h ↔ ∃ f ≠ 0, h = Δ.dl f) ∧
  (∀ (D : C.Dv) (h : C.F), h ∈ Δ.FormsWithBoundedPoles (p • D) → Δ.CartierOperator p h ∈ Δ.FormsWithBoundedPoles D) ∧
  (∀ (D E : C.Dv) (h : C.F), h ∈ Δ.FormsWithBoundedPoles (p • D + E) → 0 ≤ E → (∀ V, E V ≤ 1) →
    Δ.CartierOperator p h ∈ Δ.FormsWithBoundedPoles (D + E)) ∧
  ∀ (V : C.CurvePlace₂) (h : C.F), Δ.rs V (Δ.CartierOperator p h) ^ p = Δ.rs V h ∧
    ∀ τ : C.F, B.IsUnif V τ → Δ.rs V h = C.cf V τ 1 (h / Δ.dr τ)

def ResidueStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  (∀ h : C.F, ∑ᶠ V, Δ.rs V h = 0) ∧ B.HDiv.deg Δ.K₀ = 2 * (C.g : ℤ) - 2 ∧ C.ℓ Δ.K₀ = C.g ∧
  ∀ D : C.Dv, (∀ ξ : C.CurvePlace₂ →₀ C.F, (∃ f, IsCongruentModAdeles C D ξ f) ↔ ∀ h ∈ Δ.FormsWithBoundedPoles (-D), Δ.pr ξ h = 0) ∧
    ∀ (φ : Δ.FormsWithBoundedPoles (-D) →ₗ[Ω] Ω) (V : C.CurvePlace₂), ∃ x : C.F, ∀ h : Δ.FormsWithBoundedPoles (-D), φ h = Δ.rs V (x * h)

def CurveDerivationStatementA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  (∀ f : C.F, f ≠ 0 → (Δ.dl f ∈ Δ.FormsWithBoundedPoles 0 ↔ ∃ E : C.Dv, B.IsDivOf Ω C.F f (p • E))) ∧
  (∀ (f : C.F) (E : C.Dv), B.IsDivOf Ω C.F f (p • E) → f ≠ 0 →
    (Δ.dl f = 0 ↔ E ∈ B.Prin Ω C.F)) ∧
  ((Submodule.span Ω {h | h ∈ Δ.FormsWithBoundedPoles 0 ∧ Δ.CartierOperator p h = h} : Set C.F) =
    {h | ∀ e : ℕ, ∃ h' ∈ Δ.FormsWithBoundedPoles 0, (Δ.CartierOperator p)^[e] h' = h})

def DerOn {R : Type} [Field R] (S : Subfield R) (δ : R → R) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, δ a ∈ S ∧ δ (a + b) = δ a + δ b ∧ δ (a * b) = a * δ b + b * δ a

def IsDerivationLiftToFunctions (C : Cv K Ω) (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) : Prop :=
  DerOn (C.FunctionSubfieldOver L) δ ∧ ∀ a ∈ L, δ (algebraMap Ω C.F a) = algebraMap Ω C.F (D a)

namespace CoordinateDerivation₂

variable {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)

def IsPolarPartOfDerivation (L : IntermediateField K Ω) (δ : C.F → C.F) (ξ : C.CurvePlace₂ →₀ C.F) : Prop :=
  ∀ (V : C.CurvePlace₂), ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → δ f - ξ V * Δ.dr f ∈ V.1

def IsKodairaSpencerMap (L : IntermediateField K Ω) (D : Ω → Ω) (ks : C.F → Ω) : Prop :=
  ∀ (δ : C.F → C.F) (ξ : C.CurvePlace₂ →₀ C.F), IsDerivationLiftToFunctions C L D δ → Δ.IsPolarPartOfDerivation L δ ξ →
    ∀ q ∈ B.LSp (2 • Δ.K₀), Δ.pr ξ q = ks q

end CoordinateDerivation₂

def KodairaSpencerStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω), DerOn L.toSubfield D →
  (∃ (δ : C.F → C.F), ∃ x ∈ C.FunctionSubfieldOver L, IsDerivationLiftToFunctions C L D δ ∧ Δ.IsPolarPartOfDerivation L δ (Finsupp.single C.inf x)) ∧
  (∃ ks : C.F → Ω, Δ.IsKodairaSpencerMap L D ks) ∧
  (∀ δ δ' : C.F → C.F, IsDerivationLiftToFunctions C L D δ → IsDerivationLiftToFunctions C L D δ' →
    ∀ f ∈ C.FunctionSubfieldOver L, δ' f - δ f = (δ' Δ.t₀ - δ Δ.t₀) * Δ.dr f) ∧
  (∀ (δ : C.F → C.F) (t : C.F) (V : C.CurvePlace₂) (a : Ω), IsDerivationLiftToFunctions C L D δ → t ∈ C.FunctionSubfieldOver L →
    B.IsUnif V (t - algebraMap Ω C.F a) → δ t ∈ V.1 → ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → δ f ∈ V.1) ∧
  ∀ (δ : C.F → C.F) (V : C.CurvePlace₂) (τ : C.F) (j : ℤ), IsDerivationLiftToFunctions C L D δ → C.IsRationalPointOver L V → τ ∈ C.FunctionSubfieldOver L →
    B.IsUnif V τ → δ τ = 0 → ∀ f ∈ C.FunctionSubfieldOver L, C.cf V τ j (δ f) = D (C.cf V τ j f)

def CurveDerivationStatementB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (E : IntermediateField K Ω) (g' : C.F) (Y Y' : C.Dv), B.IsDivOf Ω C.F g' (p • Y' - Y) → g' ≠ 0 →
    Y ∈ RationallySpannedDivisors C E → Y' ∈ B.DegreeZeroDivisors Ω C.F → Δ.dl g' ∈ C.FunctionSubfieldOver E → ∀ a ∈ C.fl Y', a ^ p ∈ E

def R2 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    ∀ (φ : u) (y : C.CurvePlace₂), ∃ h : Δ.dr φ ∈ u, rd ⟨_, h⟩ = Δ.dr (rd φ) ∧
      s.SpecializesTo₂ (∑ᶠ (x : C.CurvePlace₂) (_ : rp x = y), Δ.rs x φ) (Δ.rs y (rd φ))

end PadicSections.G.Mv
