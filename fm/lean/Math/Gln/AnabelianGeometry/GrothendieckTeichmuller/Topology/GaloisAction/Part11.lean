import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

def G1u : Prop := ∀ (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (τ : ℂ ≃+* ℂ)
  (t : X ≃ X') (O : Subalgebra ℂ C(X, ℂ)) (O' : Subalgebra ℂ C(X', ℂ)), ConjugateVarietyPair τ t O O' →
  ∀ x y, ∀ g ∈ P x y, ∀ g' g'', Rel τ t O O' x y g g' → Rel τ t O O' x y g g'' → g' = g''

def G1e : Prop := ∀ (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (τ : ℂ ≃+* ℂ)
  (t : X ≃ X') (O : Subalgebra ℂ C(X, ℂ)) (O' : Subalgebra ℂ C(X', ℂ)), ConjugateVarietyPair τ t O O' →
  ∀ x y, ∀ g ∈ P x y, ∃ g', Rel τ t O O' x y g g'

def galoisUniquenessImplication : Prop := C1 → C3 → R2 → G1u
def galoisExistenceImplication : Prop := C1 → C2 → R2 → R3 → R4 → G1e

theorem G1_of_G1u_of_G1e (hu : G1u) (he : G1e) : G1 := by
  intro X X' _ _ τ t O O' hc x y g hg
  obtain ⟨g', h'⟩ := he X X' τ t O O' hc x y g hg
  exact ⟨g', h', fun g'' h'' => hu X X' τ t O O' hc x y g hg g'' g' h'' h'⟩

theorem galoisExistsUniqueImplication_of_unique_of_exists (hu : galoisUniquenessImplication) (he : galoisExistenceImplication) : galoisExistsUniqueImplication := fun c1 c2 c3 r2 r3 r4 =>
  G1_of_G1u_of_G1e (hu c1 c3 r2) (he c1 c2 r2 r3 r4)

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
