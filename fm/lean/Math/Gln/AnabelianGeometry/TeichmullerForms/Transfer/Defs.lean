import Gln.AnabelianGeometry.TeichmullerForms.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open MeasureTheory

def Place : Type := Option Nat.Primes × (Qbar ≃ₐ[ℚ] Qbar)

def chosenAbs : Option Nat.Primes → AbsoluteValue Qbar ℝ
  | none => NumberField.place (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom
  | some ℓ =>
    haveI : Fact ℓ.1.Prime := ⟨ℓ.2⟩
    NumberField.place (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ_[ℓ.1]).toRingHom

def Place.abs (w : Place) : AbsoluteValue Qbar ℝ :=
  (chosenAbs w.1).comp (f := (w.2 : Qbar →+* Qbar)) w.2.injective

instance instMeasureSpacePlace : MeasureSpace Place :=
  letI : MeasurableSpace (Option Nat.Primes) := ⊤
  letI := borel (Qbar ≃ₐ[ℚ] Qbar)
  haveI : BorelSpace (Qbar ≃ₐ[ℚ] Qbar) := ⟨rfl⟩
  (⟨Measure.count.prod (Measure.haarMeasure ⊤)⟩ : MeasureSpace (Option Nat.Primes × (Qbar ≃ₐ[ℚ] Qbar)))

variable {F : Type} [Field F] [Algebra Qbar F]

variable (F) in
@[ext] structure Point where
  ring : ValuationSubring F
  algebraMap_mem : ∀ c, algebraMap Qbar F c ∈ ring
  exists_value : ∀ f ∈ ring, ∃ c, f - algebraMap Qbar F c ∈ ring.nonunits

open scoped Classical in
def Point.value (z : Point F) (f : F) : Qbar :=
  if h : f ∈ z.ring then (z.exists_value f h).choose else 0

instance instCoeFunPointForallQbar : CoeFun (Point F) fun _ => F → Qbar := ⟨Point.value⟩

structure IsLinearSystem (X : IntermediateField Qbar F) (t : Set F) : Prop where
  finite : t.Finite
  nonempty : t.Nonempty
  zero_notMem : 0 ∉ t
  subset : t ⊆ X

def sections (K : IntermediateField Qbar F) (t : Set F) : Submodule Qbar F :=
  .span Qbar {f | f ∈ K ∧ ∀ z : Point F, ∃ s ∈ t, ∃ h ∈ z.ring, f = h * s}

def Dominated (v : AbsoluteValue Qbar ℝ) (t : Set F) (c : ℝ) (f : F) : Prop :=
  ∀ z : Point F, ∃ s ∈ t, ∃ h ∈ z.ring, f = h * s ∧ v (z h) ≤ c

def FiniteHeight {M : Submodule Qbar F} (t : Set F) (Λ : M →ₗ[Qbar] Qbar) : Prop :=
  ∃ h : Place → ℝ, Integrable h ∧
    ∀ᵐ w : Place, ∀ (f : M) (c : ℝ), Dominated w.abs t c f.1 → w.abs (Λ f) ≤ Real.exp (h w) * c

def chart (K : IntermediateField Qbar F) (t : Set F) (s : F) : Subalgebra Qbar F :=
  K.toSubalgebra ⊓ (integralClosure (Algebra.adjoin Qbar ((· / s) '' t)) F).restrictScalars Qbar

namespace Point

def InChart (z : Point F) (t : Set F) (s : F) : Prop := s ∈ t ∧ ∀ s' ∈ t, s' / s ∈ z.ring

def stalk (z : Point F) (K : IntermediateField Qbar F) (t : Set F) : Set F :=
  {f | ∃ s, z.InChart t s ∧ ∃ b ∈ chart K t s, z b ≠ 0 ∧ b * f ∈ chart K t s}

def SameCentre (K : IntermediateField Qbar F) (t : Set F) (z z' : Point F) : Prop :=
  ∃ s, z.InChart t s ∧ z'.InChart t s ∧ ∀ f ∈ chart K t s, z f = z' f

def IsFixedBy (z : Point F) (K : IntermediateField Qbar F) (t : Set F) (σ : F → F) : Prop :=
  ∀ s, z.InChart t s → ∀ f ∈ chart K t s, z f = 0 → z (σ f) = 0

def Equivalent (X₀ : Subfield F) (K : IntermediateField Qbar F) (t : Set F) (z z' : Point F) : Prop :=
  ∃ s : Finset Qbar, ∀ τ : Qbar ≃+* Qbar, (∀ c ∈ s, τ c = c) → ∃ σ : F ≃ₐ[X₀] F,
    (∀ c, σ (algebraMap Qbar F c) = algebraMap Qbar F (τ c)) ∧ z.IsFixedBy K t σ ∧ z'.IsFixedBy K t σ

end Point

def IsFree (X : IntermediateField Qbar F) (t e : Set F) : Prop :=
  IsLinearSystem X e ∧ ∀ z : Point F, ∃ s ∈ e, ∀ s' ∈ e, s' / s ∈ z.stalk X t

variable {d : ℕ}

variable (F d) in
structure Coordinates where
  x : Fin d → F
  D : Fin d → Derivation Qbar F F
  isAlgebraic : Algebra.IsAlgebraic (IntermediateField.adjoin Qbar (Set.range x)) F
  D_x : ∀ i j, D i (x j) = if i = j then 1 else 0

def Coordinates.jacobian (C : Coordinates F d) (y : Fin d → F) : F :=
  (Matrix.of fun i j => C.D i (y j)).det

def Coordinates.topForms (C : Coordinates F d) (e : Set F) : Submodule Qbar F :=
  .span Qbar {f | ∀ z : Point F, ∃ s ∈ e, ∃ y : Fin d → F, (∀ i, y i ∈ z.ring) ∧
    ∃ h ∈ z.ring, f = h * s * C.jacobian y}

end MainClauses.AnabelianReciprocity.Forms.Transfer
