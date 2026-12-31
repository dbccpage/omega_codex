import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Markings
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Unramified

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
open Filter Topology
open Forms.Rigidity (IsFunctionField genus)
open scoped Pointwise

theorem exists_level (k : Type) {F Ω : Type} [Field k] [CharZero k] [Field F] [Field Ω] [Algebra k F]
    [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [IsFunctionField k F] [IsAlgClosure F Ω]
    (M : Subgroup Gal(Ω/F)) (hM : IsOpen (M : Set Gal(Ω/F))) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra F L) (_ : Algebra L Ω)
      (_ : IsScalarTower k F L) (_ : IsScalarTower k L Ω) (_ : IsScalarTower F L Ω)
      (_ : IsFunctionField k L) (_ : IsAlgClosure L Ω), Module.finrank F L = M.index ∧
      ∀ γ, γ ∈ M ↔ ∃ δ : Gal(Ω/L), δ.restrictScalars F = γ := by
  have := Algebra.charZero_of_charZero k F
  let L := IntermediateField.fixedField M
  have e : L.fixingSubgroup = M :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨M, M.isClosed_of_isOpen hM⟩
  have : FiniteDimensional F L := (InfiniteGalois.isOpen_iff_finite L).1 (by rwa [e])
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, .to₁₃₄ k F L Ω,
    inferInstance, Forms.Rigidity.IsFunctionField.of_finite k F L, ⟨IsAlgClosure.isAlgClosed F, inferInstance⟩,
    by rw [L.finrank_eq_fixingSubgroup_index, e], fun γ => ⟨fun h => ?_, ?_⟩⟩
  · exact ⟨.ofRingEquiv (f := γ.toRingEquiv) (e.ge h), rfl⟩
  · rintro ⟨δ, rfl⟩
    exact e.le δ.commutes

section
variable (p : ℕ) [Fact p.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra (PadicAlgCl p) Ω]
  [Algebra F Ω]

def inertia : Set Gal(Ω/F) := {γ | ∃ w : Forms.Rigidity.Place (PadicAlgCl p) Ω, γ • w.ring = w.ring}

variable {F Ω}

structure IsInvariantCharacter (M : Subgroup Gal(Ω/F)) (β : Gal(Ω/F) → ℤ_[p]) : Prop where
  isOpen : IsOpen (M : Set Gal(Ω/F))
  continuous : Continuous β
  map_mul : ∀ γ ∈ M, ∀ δ ∈ M, β (γ * δ) = β γ + β δ
  unramified : ∀ γ ∈ inertia p F Ω, γ ∈ M ∧ β γ = 0
  invariant : ∀ s : Finset Ω, ∀ᶠ σ : Gal(PadicAlgCl p/ℚ_[p]) in 𝓝 1, ∃ ε : Ω ≃+* Ω,
    (∀ c, ε (algebraMap _ Ω c) = algebraMap _ Ω (σ c)) ∧ (∀ y ∈ s, ε y = y) ∧
    ∀ γ ∈ M, ∀ γ' ∈ M, (∀ x, ε (γ x) = γ' (ε x)) → β γ' = β γ

structure EssentialCocycle {ι : Type} (S : ι → Finset Gal(Ω/F)) where
  A : Type
  [ring : NormedCommRing A]
  [algebra : NormedAlgebra ℂ_[p] A]
  [ultrametric : IsUltrametricDist A]
  [action : MulSemiringAction Gal(Ω/F) A]
  [isometric : IsIsometricSMul Gal(Ω/F) A]
  [linear : SMulCommClass Gal(Ω/F) ℂ_[p] A]
  ax : ∀ x : A, ∀ ε > 0, ∃ y, ‖x - y‖ ≤ ε ∧ IsOpen {γ : Gal(Ω/F) | γ • y = y} ∧
    ∀ γ : Gal(Ω/F), γ • x = x → γ • y = y
  tate : ∀ (M : Subgroup Gal(Ω/F)) β, IsInvariantCharacter p M β →
    ∃ x : A, ∀ γ ∈ M, γ • x - x = algebraMap ℚ_[p] ℂ_[p] (β γ) • 1
  z : Gal(Ω/F) → A
  continuous : Continuous z
  cocycle : ∀ γ δ, z (γ * δ) = γ • z δ + z γ
  coboundary : ∀ i, ∃ x : A, ∀ γ, γ ∈ S i ∨ γ ∈ inertia p F Ω → γ • x + z γ = x
  far : ∃ ε > 0, ∀ x : A, ∃ γ, ε < ‖γ • x + z γ - x‖

end

def EssentialCocyclesExist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra (PadicAlgCl p) F]
    [Algebra (PadicAlgCl p) Ω] [Algebra F Ω] [IsScalarTower (PadicAlgCl p) F Ω]
    [IsFunctionField (PadicAlgCl p) F] [IsAlgClosure F Ω] (ι : Type) [Finite ι] [Nonempty ι]
    (S : ι → Finset Gal(Ω/F)), 2 ≤ genus (PadicAlgCl p) F →
    (∀ i, (S i).card < genus (PadicAlgCl p) F) → Nonempty (EssentialCocycle p S)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
