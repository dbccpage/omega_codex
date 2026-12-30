import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

structure FieldCurve (k : Type) [Field k] where
  Ω : Type
  [field : Field Ω]
  [algebra : Algebra k Ω]
  [isAlgClosed : IsAlgClosed Ω]
  F : IntermediateField k Ω
  fg : F.FG
  trdeg : Algebra.trdeg k F = 1
  constants : algebraicClosure k F = ⊥
  algebraic : Algebra.IsAlgebraic F Ω
  cusps : Set (ValuationSubring F)
  finite : cusps.Finite

namespace FieldCurve
attribute [instance] field algebra isAlgClosed algebraic
variable {k : Type} [Field k] (C : FieldCurve k)

def places : Set (ValuationSubring C.Ω) := {V | V ≠ ⊤ ∧ ∀ x, IsAlgebraic k x → x ∈ V}

def inertia (V : ValuationSubring C.Ω) : Set (C.Ω ≃ₐ[C.F] C.Ω) :=
  {s | ∀ x ∈ V, V.valuation (s x - x) < 1}

def geometric : Subgroup (C.Ω ≃ₐ[C.F] C.Ω) := fixingSubgroup _ {x : C.Ω | IsAlgebraic k x}

def kernel : Subgroup (C.Ω ≃ₐ[C.F] C.Ω) :=
  (Subgroup.closure {s | ∃ V ∈ C.places, V.comap (algebraMap C.F C.Ω) ∉ C.cusps ∧
    s ∈ C.inertia V}).topologicalClosure

end FieldCurve

structure Extension.Model {K : Type} [Field K] (X : Extension K) (k : Type) [Field k]
    [Algebra K k] where
  C : FieldCurve k
  θ : AlgebraicClosure K →+* C.Ω
  θ_algebraMap : ∀ x : K, θ (algebraMap K _ x) = algebraMap k _ (algebraMap K k x)
  f : (C.Ω ≃ₐ[C.F] C.Ω) →* X.E
  continuous : Continuous f
  proj_apply : ∀ s y, θ (X.proj (f s) y) = s (θ y)
  ker : f.ker ⊓ C.geometric = C.kernel
  map : C.geometric.map f = X.Δ
  cuspGroups : X.cuspGroups = {I : Subgroup X.E | ∃ V ∈ C.places,
    V.comap (algebraMap C.F C.Ω) ∈ C.cusps ∧ (I : Set X.E) = f '' C.inertia V}

def Extension.curvePlaces {K : Type} [Field K] [NumberField K] (X : Extension K) : Set (Place K) :=
  {v | Nonempty (X.Model (v.adicCompletion K))}

def LocalToGlobal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime], X.IsHyperbolic →
    NaturalDensityOne X.curvePlaces → X.FinitelyRamified p → Nonempty (X.Model K)

def TypeOfModel : Prop :=
  ∀ (K k : Type) [Field K] [CharZero K] [Field k] [Algebra K k] (X : Extension K), X.Model k →
    (∃ x y : X.Δ, x * y ≠ y * x) → ∃ g n, 2 < 2 * g + n ∧ X.HasType g n

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
