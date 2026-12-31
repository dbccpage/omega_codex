import Gln.AnabelianGeometry.ProPReciprocityLaw.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open Filter

variable {p : ℕ} [Fact p.Prime]

def IsInertial (σ : PadicAlgCl p ≃+* PadicAlgCl p) : Prop :=
  (∀ z, ‖σ z‖ = ‖z‖) ∧ ∀ z, ‖z‖ ≤ 1 → ‖σ z - z‖ < 1

def TwistsTo (σ : PadicAlgCl p ≃+* PadicAlgCl p) (c c' : ℂ_[p]) : Prop :=
  ∀ s : ℂ_[p] →+* ℂ_[p], Continuous s → (∀ z : PadicAlgCl p, s z = σ z) →
    c' = algebraMap ℚ_[p] ℂ_[p] ((cyclotomicCharacter (PadicAlgCl p) p σ : ℤ_[p]ˣ) : ℤ_[p]) * s c

def IsHyperelliptic (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  ∃ x : F, Module.finrank (IntermediateField.adjoin k {x}) F = 2

def HasGram {G k : Type} [Group G] [Field k] (φ : G → k) (d : ℕ) (N : Set G) : Prop :=
  ∃ n : Fin (d ^ 2) → G, (∀ i, n i ∈ N) ∧ (Matrix.of fun i j => φ (n i * n j)).det ≠ 0

def adjoint {G k : Type} [Group G] [Field k] (φ : G → k) (γ : G) : k := φ γ * φ γ⁻¹ - 1

section
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

def FixesClass (α : MulAut P) (y : P) : Prop := α y * y⁻¹ ∈ (commutator P).topologicalClosure

def memberTrace (t : Character p P) (α : MulAut P) : PadicAlgCl p :=
  LinearMap.trace _ _ (memberAction t α)

def IsIwasawa (f : Character p P → PadicAlgCl p) : Prop :=
  ∀ U : OpenNormalSubgroup P, ∃ μ : P →₀ ℤ_[p], ∀ t : Character p P, U.toSubgroup ≤ t.ker →
    f t = μ.sum fun y c => algebraMap ℚ_[p] (PadicAlgCl p) c * t y

variable (X : Curve p (PadicAlgCl p) P)

def torelli : Set (MulAut P) :=
  {α | (∃ σ : Gal(PadicAlgCl p/ℚ_[p]), σ.toRingEquiv ∈ X.galois ∧ X.aut σ.toRingEquiv = α) ∧
    ∀ y, FixesClass α y}

def IsWeightOne (m : P → ℂ_[p]) : Prop :=
  Continuous m ∧ (∀ x y, m (x * y) = m x + m y) ∧
    ∀ᶠ σ in localGalois p, ∀ y, TwistsTo σ (m y) (m (X.aut σ y))

structure IsDeep (g : ℕ) : Prop where
  surface : IsProSurfaceGroup p g P
  six_le : 6 ≤ g
  dvd : p ∣ g - 1
  not_hyperelliptic : ¬ IsHyperelliptic (PadicAlgCl p) (X.level ⊤)

end

variable (p)

def TateInertia : Prop :=
  ∀ c : ℂ_[p], (∀ᶠ σ in localGalois p, IsInertial σ → TwistsTo σ c c) → c = 0

variable (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

def Monsky : Prop :=
  ∀ (f : Character p P → PadicAlgCl p) (t : Character p P), IsIwasawa f → IsOpen (t.ker : Set P) →
    f t ≠ 0 → ∀ᶠ s in generic p P, f s ≠ 0

def InvariantSupport : Prop :=
  ∀ (f : Character p P → PadicAlgCl p) (t : Character p P) (A : Set (MulAut P)), IsIwasawa f →
    IsOpen (t.ker : Set P) → (∀ α ∈ A, Continuous α) →
    (∀ α ∈ A, ∀ s : Character p P, IsOpen (s.ker : Set P) → s ^ p = 1 → s.comp α.toMonoidHom = s) →
    (∀ α ∈ A, ∃ i > 0, ∀ s : Character p P, IsOpen (s.ker : Set P) →
      f (s.comp (α ^ i).toMonoidHom) = f s) →
    (∀ y, (∀ α ∈ A, FixesClass α y) → t y = 1) → f t = f 1

def MagnusTrace (g : ℕ) : Prop :=
  ∀ α : MulAut P, Continuous α → (∀ y, FixesClass α y) →
    ∃ f : Character p P → PadicAlgCl p, IsIwasawa f ∧ f 1 = (2 * g - 2 : ℕ) ∧
      ∀ t : Character p P, IsOpen (t.ker : Set P) → t ≠ 1 → f t = memberTrace t α

variable {p P} in
def BigAtCharacter (X : Curve p (PadicAlgCl p) P) (g : ℕ) : Prop :=
  ∃ t : Character p P, IsOpen (t.ker : Set P) ∧ t ≠ 1 ∧
    (∀ y, (∀ m, IsWeightOne X m → m y = 0) → t y = 1) ∧
    HasGram (adjoint (memberTrace t)) ((2 * g - 2) ^ 2 - 1) (torelli X)

end MainClauses.AnabelianReciprocity.ProP.Density
