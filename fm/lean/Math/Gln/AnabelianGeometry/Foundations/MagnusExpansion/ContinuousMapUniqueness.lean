import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FreeGroupSymbols

namespace PadicSections
namespace MagnusFiltration

theorem ExistUniq.eq {ι F M : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (x : ι → F) (hd : Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F))
    [Group M] (φ ψ : F →* M) (hφ : IsOpen (φ.ker : Set F)) (hψ : IsOpen (ψ.ker : Set F))
    (h : ∀ i, φ (x i) = ψ (x i)) : φ = ψ := by
  let E := φ.eqLocus ψ
  have hle : φ.ker ⊓ ψ.ker ≤ E := by
    intro f hf
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hf
    show φ f = ψ f
    rw [hf.1, hf.2]
  have hEo : IsOpen (E : Set F) :=
    Subgroup.isOpen_mono hle (by rw [Subgroup.coe_inf]; exact hφ.inter hψ)
  have hEc : IsClosed (E : Set F) := Subgroup.isClosed_of_isOpen E hEo
  have hcl : Subgroup.closure (Set.range x) ≤ E := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hU : (E : Set F) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hd.closure_eq]
    exact hEc.closure_subset_iff.2 hcl
  ext f
  have : f ∈ (E : Set F) := by rw [hU]; trivial
  exact this

end MagnusFiltration
end PadicSections
