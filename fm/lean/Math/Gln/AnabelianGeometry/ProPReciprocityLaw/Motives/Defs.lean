import Gln.AnabelianGeometry.ProPReciprocityLaw.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Matrix AnabelianReciprocityLaw Family

def IsDefinedOver (S : Set ℂ) {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∀ β β', IsAlgebraic (IntermediateField.adjoin ℚ S) (null Ω β / null Ω β')

def IsLieEigenvalue {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (φ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ)
    (z : ℂ) : Prop := ∃ x, φ.map Int.cast *ᵥ x = z • x ∧ periods Ω *ᵥ x ≠ 0

section parts
variable {p : ℕ} [Fact p.Prime]

abbrev extend {m n : Type} (γ : Matrix m n ℤ_[p]) : Matrix m n (PadicAlgCl p) :=
  γ.map ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom)

variable {k : Type} [Field k] (j : k →+* ℂ) (S : Set k) {V : Type} [AddCommGroup V]
  [Module (PadicAlgCl p) V] (R : (k ≃+* k) → Module.End (PadicAlgCl p) V)

structure Eigenspace where
  g : ℕ
  Ω : Matrix (Fin g) (Fin g) ℂ
  isPeriodMatrix : IsPeriodMatrix Ω
  isDefinedOver : IsDefinedOver (j '' S) Ω
  φ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ
  isHom : IsHom Ω Ω φ
  eigenvalue : PadicAlgCl p
  incl : V →ₗ[PadicAlgCl p] Fin (g + g) → PadicAlgCl p
  injective : Function.Injective incl
  mem_range : ∀ x, x ∈ LinearMap.range incl ↔ φ.map Int.cast *ᵥ x = eigenvalue • x
  equivariant : ∀ᶠ σ in globalGalois k, ∀ σ' : ℂ ≃+* ℂ, (∀ c, σ' (j c) = j (σ c)) →
    ∃ γ, IsTateMatrix (l := p) σ' Ω Ω γ ∧ ∀ v, incl (R σ v) = extend γ *ᵥ incl v

structure Part extends Eigenspace j S R where
  irreducible : Irreducible (minpoly ℚ (φ.map (Int.cast : ℤ → ℚ)))

variable {j S R} in
def Eigenspace.IsOfPrymType (A : Eigenspace j S R) : Prop :=
  ∃ a N : ℕ, 0 < a ∧ 0 < N ∧ IsPrimitiveRoot (A.eigenvalue / N) (p ^ a) ∧
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (p ^ a) → IsLieEigenvalue A.Ω A.φ (N * ζ)

end parts

structure IsGeometricMarking (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    {X : Extension K} {P : Type} [Group P] [TopologicalSpace P] (m : Marking X P) : Prop where
  center_eq_bot : Subgroup.center X.Δ = ⊥
  unramified : ∀ᶠ v in cofinite, IsUnramifiedAt X v
  exists_curve : ∀ ι : AlgebraicClosure K →+* PadicAlgCl p,
    ∃ C : Curve p (PadicAlgCl p) P, m.Induces ι (localGalois p) C.aut

variable (p : ℕ) [Fact p.Prime]

def CurveMembersAreParts : Prop :=
  ∀ (g : ℕ) (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P] (C : Curve p (PadicAlgCl p) P) (t : Character p P)
    (j : PadicAlgCl p →+* ℂ), IsProSurfaceGroup p g P → 2 ≤ g → IsOpen (t.ker : Set P) → t ≠ 1 →
    0 < Module.finrank (PadicAlgCl p) (Member t) →
    ∃ A : Part j C.constants fun σ => memberAction t (C.aut σ), A.IsOfPrymType

def GlobalMembersAreParts : Prop :=
  ∀ (g : ℕ) (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P] (K : Type) [Field K] [NumberField K] (X : Extension K)
    (m : Marking X P) (ι : AlgebraicClosure K →+* PadicAlgCl p)
    (Ψ : (PadicAlgCl p ≃+* PadicAlgCl p) → MulAut P) (t : Character p P) (j : PadicAlgCl p →+* ℂ),
    IsProSurfaceGroup p g P → IsGeometricMarking p m → m.Induces ι (globalGalois _) Ψ →
    IsOpen (t.ker : Set P) → 1 < Module.finrank (PadicAlgCl p) (Member t) →
    ActsIrreducibly t (globalGalois _) Ψ → Nonempty (Part j ∅ fun σ => memberAction t (Ψ σ))

def Faltings : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), IsPeriodMatrix Ω → IsDefinedOver ∅ Ω →
    letI D := Submodule.span ℚ_[p] ((Matrix.map · (Int.cast : ℤ → ℚ_[p])) '' {φ | IsHom Ω Ω φ})
    (∀ W : Submodule ℚ_[p] (Fin (g + g) → ℚ_[p]), (∀ᶠ σ in globalGalois ℂ, ∀ γ,
        IsTateMatrix (l := p) σ Ω Ω γ → ∀ x ∈ W, γ.map PadicInt.Coe.ringHom *ᵥ x ∈ W) →
      ∃ e ∈ D, e * e = e ∧ LinearMap.range e.mulVecLin = W) ∧
    ∀ M, (∀ᶠ σ in globalGalois ℂ, ∀ γ, IsTateMatrix (l := p) σ Ω Ω γ →
      Commute M (γ.map PadicInt.Coe.ringHom)) → M ∈ D

end MainClauses.AnabelianReciprocity.ProP.Motives
