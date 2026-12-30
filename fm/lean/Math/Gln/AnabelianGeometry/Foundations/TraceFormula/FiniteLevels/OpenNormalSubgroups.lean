import Mathlib

namespace PadicSections
namespace G
namespace FinitelyManyOpenNormalSubgroups

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

theorem homEq_of_dense {F : Type} [Group F] {d : ℕ} {x : Fin d → D}
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (φ ψ : D →* F) (hφ : IsOpen ((φ.ker : Subgroup D) : Set D))
    (hψ : IsOpen ((ψ.ker : Subgroup D) : Set D)) (h : ∀ i, φ (x i) = ψ (x i)) : φ = ψ := by
  have h1 : Subgroup.closure (Set.range x) ≤ φ.eqLocus ψ := by
    rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact h i
  have h2 : φ.ker ⊓ ψ.ker ≤ φ.eqLocus ψ := by
    intro g hg
    have a : φ g = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_inf.mp hg).1
    have b : ψ g = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_inf.mp hg).2
    show φ g = ψ g
    rw [a, b]
  have hE : IsOpen ((φ.eqLocus ψ : Subgroup D) : Set D) :=
    Subgroup.isOpen_mono h2 (by rw [Subgroup.coe_inf]; exact hφ.inter hψ)
  have hC := Subgroup.isClosed_of_isOpen _ hE
  have hall : ((φ.eqLocus ψ : Subgroup D) : Set D) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hx.closure_eq]
    exact closure_minimal h1 hC
  ext g
  have : g ∈ ((φ.eqLocus ψ : Subgroup D) : Set D) := by rw [hall]; trivial
  exact this

theorem exists_perm_ker (N : Subgroup D) [N.Normal] (m : ℕ) (hm0 : m ≠ 0) (hm : N.index = m) :
    ∃ φ : D →* Equiv.Perm (Fin m), φ.ker = N := by
  haveI : Finite (D ⧸ N) := Subgroup.index_ne_zero_iff_finite.mp (hm ▸ hm0)
  let e : D ⧸ N ≃ Fin m := (Finite.equivFin (D ⧸ N)).trans (finCongr (by rw [← hm]; rfl))
  let φ : D →* Equiv.Perm (Fin m) := (e.permCongrHom.toMonoidHom).comp
    ((MulAction.toPermHom (D ⧸ N) (D ⧸ N)).comp (QuotientGroup.mk' N))
  refine ⟨φ, ?_⟩
  ext g
  rw [MonoidHom.mem_ker]
  simp only [φ, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply]
  constructor
  · intro h
    have h' : ((g : D ⧸ N)) = 1 := by
      have := congrArg (fun p : Equiv.Perm (D ⧸ N) => p 1) h
      simpa using this
    exact (QuotientGroup.eq_one_iff g).mp h'
  · intro h
    rw [(QuotientGroup.eq_one_iff g).mpr h, map_one]

theorem finite_normal_open_index {d : ℕ} {x : Fin d → D}
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D)) (m : ℕ) (hm0 : m ≠ 0) :
    {N : Subgroup D | N.Normal ∧ IsOpen (N : Set D) ∧ N.index = m}.Finite := by
  let T := {φ : D →* Equiv.Perm (Fin m) // IsOpen ((φ.ker : Subgroup D) : Set D)}
  have hT : Finite T := by
    refine Finite.of_injective (fun φ : T => fun i => φ.1 (x i)) ?_
    intro φ ψ h
    exact Subtype.ext (homEq_of_dense hx φ.1 ψ.1 φ.2 ψ.2 (fun i => congrFun h i))
  refine (Set.finite_range (fun φ : T => φ.1.ker)).subset ?_
  rintro N ⟨hN, hO, hi⟩
  haveI := hN
  obtain ⟨φ, hφ⟩ := exists_perm_ker N m hm0 hi
  exact ⟨⟨φ, by rw [hφ]; exact hO⟩, hφ⟩

end FinitelyManyOpenNormalSubgroups
end G
end PadicSections
