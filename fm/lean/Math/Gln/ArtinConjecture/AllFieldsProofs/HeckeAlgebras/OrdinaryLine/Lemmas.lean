import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Statement
set_option autoImplicit false
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ThetaMeasures

section defs
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {P : Finset (Pl E)}

def xiP (x : P → Fin N → ℂˣ) (e : P → Fin N → ℤ) : ℂ := ∏ w, ∏ i, ((x w i ^ e w i : ℂˣ) : ℂ)

def IsDominantAtPlaces (e : P → Fin N → ℤ) : Prop := ∀ w, Monotone (e w)

variable (N P) in
def IntegralGLProduct₂ : Subgroup (LocalGLProduct₂ E N P) := Subgroup.pi Set.univ fun w => SymplecticTransfer.IntegralGLSubgroup w.1 (Fin N)

variable (N P) in
def DiagonalUnits₂ : Set (LocalGLProduct₂ E N P) :=
  {g | ∀ w, ∃ u : Fin N → (Fv E w.1)ˣ, (∀ i, ‖((u i : (Fv E w.1)ˣ) : Fv E w.1)‖ = 1) ∧ g w = SymplecticTransfer.dg u}

variable {V : Type} [AddCommGroup V] [Module ℂ V]

structure LineHyp (π : Representation ℂ (LocalGLProduct₂ E N P) V) (r : P → ℕ) (v : AbsoluteValue ℂ ℝ) (x : P → Fin N → ℂˣ) : Prop where
  fin : FiniteDimensional ℂ (levelInvariants π (PrincipalCongruenceProduct N P r))
  simple : ∀ W : Submodule ℂ V, W ≤ levelInvariants π (PrincipalCongruenceProduct N P r) → (∀ g, ∀ m ∈ W, hk π (PrincipalCongruenceProduct N P r) g m ∈ W) →
    W = ⊥ ∨ W = levelInvariants π (PrincipalCongruenceProduct N P r)
  nonarch : IsNonarchimedean v
  mono : ∀ w, StrictMono fun i => v (x w i : ℂ)

def OrdinaryGeneralisedEigenspace (π : Representation ℂ (LocalGLProduct₂ E N P) V) (r : P → ℕ) (x : P → Fin N → ℂˣ) : Submodule ℂ V :=
  levelInvariants π (PrincipalCongruenceProduct N P r) ⊓ ⨅ (e : P → Fin N → ℤ) (_ : IsDominantAtPlaces e),
    Module.End.maxGenEigenspace (hk π (PrincipalCongruenceProduct N P r) (tP N P e)) (xiP x e)

structure IsCommonEigenvector (π : Representation ℂ (LocalGLProduct₂ E N P) V) (r : P → ℕ) (x : P → Fin N → ℂˣ) (y : V) : Prop where
  mem : y ∈ levelInvariants π (PrincipalCongruenceProduct N P r)
  ne : y ≠ 0
  dom : ∀ e, IsDominantAtPlaces e → hk π (PrincipalCongruenceProduct N P r) (tP N P e) y = xiP x e • y
  unit : ∀ d ∈ DiagonalUnits₂ N P, ∃ c : ℂ, π d y = c • y

end defs

def LineEig : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ) (P : Finset (Pl E)) (r : P → ℕ) (V : Type) [AddCommGroup V]
  [Module ℂ V] (π : Representation ℂ (LocalGLProduct₂ E N P) V) (v : AbsoluteValue ℂ ℝ) (x : P → Fin N → ℂˣ),
  LineHyp π r v x → OrdinaryGeneralisedEigenspace π r x ≠ ⊥ → ∃ y ∈ OrdinaryGeneralisedEigenspace π r x, IsCommonEigenvector π r x y

def LineSpan : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ) (P : Finset (Pl E)) (r : P → ℕ) (V : Type) [AddCommGroup V]
  [Module ℂ V] (π : Representation ℂ (LocalGLProduct₂ E N P) V) (v : AbsoluteValue ℂ ℝ) (x : P → Fin N → ℂˣ),
  LineHyp π r v x → ∀ y, IsCommonEigenvector π r x y →
    Submodule.span ℂ ((fun k => π k y) '' (IntegralGLProduct₂ N P : Set (LocalGLProduct₂ E N P))) = levelInvariants π (PrincipalCongruenceProduct N P r)

def LineContract : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ) (P : Finset (Pl E)) (r : P → ℕ) (V : Type)
  [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (LocalGLProduct₂ E N P) V) (v : AbsoluteValue ℂ ℝ) (x : P → Fin N → ℂˣ),
  LineHyp π r v x → ∀ y, IsCommonEigenvector π r x y →
    Submodule.span ℂ ((fun k => π k y) '' (IntegralGLProduct₂ N P : Set (LocalGLProduct₂ E N P))) = levelInvariants π (PrincipalCongruenceProduct N P r) →
    ∃ e, IsDominantAtPlaces e ∧ levelInvariants π (PrincipalCongruenceProduct N P r) ⊓ Module.End.maxGenEigenspace (hk π (PrincipalCongruenceProduct N P r) (tP N P e)) (xiP x e) ≤ ℂ ∙ y

def LineOf : Prop := LineEig → LineSpan → LineContract → Line

end ThetaMeasures
