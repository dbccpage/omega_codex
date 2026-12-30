import Gln.AnabelianGeometry.PadicSection.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection
open SectionsAndComplements.FunctionField₂ Filter Topology
open scoped Pointwise

structure Curve (p : ℕ) [Fact p.Prime] where
  k : Type
  F : Type
  Ω : Type
  [fieldk : Field k]
  [padicBaseAlgebra : Algebra ℚ_[p] k]
  [baseFiniteDimensional : FiniteDimensional ℚ_[p] k]
  [fieldF : Field F]
  [algebraF : Algebra k F]
  [fieldΩ : Field Ω]
  [algebraΩ : Algebra F Ω]
  [baseAlgebraClosure : Algebra k Ω]
  [tower : IsScalarTower k F Ω]
  [isAlgClosure : IsAlgClosure F Ω]
  isCurve : IsCurve k F
  two_le_genus : 2 ≤ genus k F

def IsProElement {G : Type} [Monoid G] [TopologicalSpace G] (l : ℕ) (γ : G) : Prop :=
  Tendsto (fun n : ℕ => γ ^ l ^ n) atTop (𝓝 1)

namespace Curve
attribute [instance] fieldk padicBaseAlgebra baseFiniteDimensional fieldF algebraF fieldΩ algebraΩ baseAlgebraClosure tower
  isAlgClosure
variable {p : ℕ} [Fact p.Prime] (X : Curve p)

instance charZero_curveBaseField : CharZero X.k :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] X.k).injective
instance charZeroF : CharZero X.F := charZero_of_injective_algebraMap (algebraMap X.k X.F).injective
instance charZeroΩ : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.k X.Ω).injective
instance isAlgClosedΩ : IsAlgClosed X.Ω := IsAlgClosure.isAlgClosed X.F

abbrev Galois := X.Ω ≃ₐ[X.F] X.Ω

abbrev Cover := IntermediateField X.F X.Ω

def geometric : X.Cover := .adjoin X.F {a : X.Ω | IsAlgebraic X.k a}

def universalCover : X.Cover :=
  .fixedField (Subgroup.closure {σ | ∃ w : ValuationSubring X.Ω, IsPlace X.k w ∧ Inertial w σ})

structure IsEtale (Z : X.Cover) : Prop where
  finite : FiniteDimensional X.F Z
  le : Z ≤ X.universalCover

structure IsSection (S : X.Cover) : Prop where
  inf : S ⊓ X.geometric = ⊥
  sup : S ⊔ X.geometric = X.universalCover

def fibre (Z : X.Cover) (v : ValuationSubring X.Ω) : Set (ValuationSubring X.Ω) :=
  {w | ∀ f ∈ Z, f ∈ w ↔ f ∈ v}

structure IsRational (Z : X.Cover) (z : ValuationSubring X.Ω) : Prop where
  isPlace : IsPlace X.k z
  value : ∀ f ∈ Z, f ∈ z → ∃ a ∈ Z, IsAlgebraic X.k a ∧ f - a ∈ z.nonunits

def IndexPrimeTo (n : ℕ) (Z : X.Cover) : Prop :=
  ∃ K ≤ X.geometric, ¬ n ∣ Module.finrank X.F K ∧ ∃ z, X.IsRational (Z ⊔ K) z

def HasOrder (w : ValuationSubring X.Ω) (f : X.Ω) (m : ℤ) : Prop :=
  ∃ π ∈ (⊥ : X.Cover), w.valuation π < 1 ∧
    (∀ a ∈ (⊥ : X.Cover), w.valuation a < 1 → w.valuation a ≤ w.valuation π) ∧
    w.valuation f = w.valuation π ^ m

def HasDivisorMod (n : ℕ) (f : X.Ω) (D : Set (ValuationSubring X.Ω)) : Prop :=
  ∀ w, IsPlace X.k w → ∃ m, X.HasOrder w f m ∧ (w ∈ D → (n : ℤ) ∣ m - 1) ∧ (w ∉ D → (n : ℤ) ∣ m)

def KillsChernClass (n : ℕ) (S : X.Cover) (z : ValuationSubring X.Ω) : Prop :=
  ∃ f ∈ S, X.HasDivisorMod n f (X.fibre ⊥ z)

def IsPadic (v : ValuationSubring X.Ω) : Prop :=
  ∀ a : ℚ_[p], algebraMap X.k X.Ω (algebraMap ℚ_[p] X.k a) ∈ v ↔ ‖a‖ ≤ 1

structure IsTypeTwo (v : ValuationSubring X.Ω) : Prop where
  isPadic : X.IsPadic v
  transcendental : ∃ t : X.Ω, ∀ P : Polynomial ℤ, P.Monic → v.valuation (Polynomial.aeval t P) = 1

def IsGaloisFixed (Z : X.Cover) (v : ValuationSubring X.Ω) : Prop :=
  ∀ σ ∈ Z.fixingSubgroup, σ • v ∈ X.fibre (Z ⊔ X.geometric) v

def genusAt (Z : X.Cover) (v : ValuationSubring X.Ω) : Cardinal :=
  residueGenus (v.comap (algebraMap Z X.Ω))

def cohomology (l : ℕ) [Fact l.Prime] (W : X.Cover) : Submodule ℚ_[l] (X.Galois → ℚ_[l]) where
  carrier := {c | ContinuousOn c W.fixingSubgroup ∧ (∀ σ ∉ W.fixingSubgroup, c σ = 0) ∧
    (∀ σ ∈ W.fixingSubgroup, ∀ τ ∈ W.fixingSubgroup, c (σ * τ) = c σ + c τ) ∧
    ∀ (w : ValuationSubring X.Ω) (σ : X.Galois), IsPlace X.k w → Inertial w σ → c σ = 0}
  zero_mem' := ⟨continuousOn_const, by simp, by simp, by simp⟩
  add_mem' := by
    rintro c d ⟨c₁, c₂, c₃, c₄⟩ ⟨d₁, d₂, d₃, d₄⟩
    refine ⟨c₁.add d₁, fun σ h => by simp [c₂ σ h, d₂ σ h], fun σ h τ h' => ?_,
      fun w σ h h' => by simp [c₄ w σ h h', d₄ w σ h h']⟩
    simp only [Pi.add_apply, c₃ σ h τ h', d₃ σ h τ h']
    ring
  smul_mem' := by
    rintro a c ⟨c₁, c₂, c₃, c₄⟩
    exact ⟨c₁.const_smul a, fun σ h => by simp [c₂ σ h],
      fun σ h τ h' => by simp [c₃ σ h τ h', mul_add], fun w σ h h' => by simp [c₄ w σ h h']⟩

def HasCharpoly (l : ℕ) [Fact l.Prime] (W : X.Cover) (γ : X.Galois) (P : Polynomial ℚ_[l]) : Prop :=
  ∃ (_ : FiniteDimensional ℚ_[l] (X.cohomology l W)) (T : Module.End ℚ_[l] (X.cohomology l W)),
    (∀ c σ, (T c).1 σ = c.1 (γ⁻¹ * σ * γ)) ∧ T.charpoly = P

end Curve
end MainClauses.AnabelianReciprocity.PadicSection
