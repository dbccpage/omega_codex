import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.OneStepLinearAlgebra

universe u

namespace PadicSections
namespace K

open B Submodule

section
variable (k F : Type u) [Field k] [Field F] [Algebra k F]

def DiagonalRepartitionMap : F →ₗ[k] (HPlace k F → F) where
  toFun := PrincipalRepartition k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def RepartitionInclusion : RepartitionSpace k F →ₗ[k] (HPlace k F → F) := (RepartitionSpace k F).subtype.restrictScalars k

variable {k F}

theorem riemannRochSpace_eq_comap_diagonal (D : HDiv k F) : LSp D = (RrA D).comap (DiagonalRepartitionMap k F) := by
  have h : {f : F | InL D f} = ((RrA D).comap (DiagonalRepartitionMap k F) : Set F) := rfl
  unfold LSp
  rw [h, Submodule.span_eq]

theorem mem_repartitionSpace_of_mem_repartitions {D : HDiv k F} {x : HPlace k F → F} (hx : x ∈ RrA D) : x ∈ RepartitionSpace k F :=
  Submodule.subset_span (Set.mem_iUnion.2 ⟨D, hx⟩)

theorem weilDifferentialsOfDivisor_eq_annihilator (D : HDiv k F) : WeilDifferentialsOfDivisor D = AnnihilatorOfSupRange (RepartitionInclusion k F) (DiagonalRepartitionMap k F) (RrA D) := by
  ext ω
  constructor
  · intro hω a ha
    obtain ⟨x, hx, y, ⟨f, rfl⟩, hxy⟩ := mem_sup.1 ha
    change x + PrincipalRepartition k f = (a : HPlace k F → F) at hxy
    let xa : RepartitionSpace k F := ⟨x, mem_repartitionSpace_of_mem_repartitions hx⟩
    have hsplit : a = xa + (a - xa) := by abel
    have h1 : ω xa = 0 := hω xa (Or.inl hx)
    have h2 : ω (a - xa) = 0 := hω _ (Or.inr ⟨f, by
      show (a : HPlace k F → F) - x = PrincipalRepartition k f
      rw [← hxy, add_sub_cancel_left]⟩)
    rw [hsplit, map_add, h1, h2, add_zero]
  · intro hω a ha
    rcases ha with h | ⟨f, hf⟩
    · exact hω a (mem_sup_left h)
    · exact hω a (mem_sup_right ⟨f, hf.symm⟩)

end

theorem weilDifferential_step_dichotomy (h1 : RepartitionSpaceAddPlace.{u}) : WeilDifferentialStepDichotomy.{u} := by
  intro k F _ _ _ hB g hg D V
  obtain ⟨t, ht⟩ := hB.1 V
  obtain ⟨he, hne, hA⟩ := h1 k F hB D V t ht
  have : FiniteDimensional k ((RrA D).comap (DiagonalRepartitionMap k F)) := by
    rw [← riemannRochSpace_eq_comap_diagonal]; exact (hg.1 D).1
  have := sup_span_comap_annihilator_dichotomy (RepartitionInclusion k F) (DiagonalRepartitionMap k F) (RrA D) (RrE D V t)
    ⟨RrE D V t, mem_repartitionSpace_of_mem_repartitions he⟩ rfl hne
  rw [riemannRochSpace_eq_comap_diagonal, riemannRochSpace_eq_comap_diagonal, weilDifferentialsOfDivisor_eq_annihilator, weilDifferentialsOfDivisor_eq_annihilator, hA]
  exact this

end K
end PadicSections
