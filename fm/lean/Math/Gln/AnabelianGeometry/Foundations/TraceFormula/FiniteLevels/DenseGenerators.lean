import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace SemidirectIntRepresentation

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

def cocycleEqualizer {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] (ρ : Representation k D M)
    (z z' : D → M) (hz : ∀ g h, z (g * h) = z g + ρ g (z h))
    (hz' : ∀ g h, z' (g * h) = z' g + ρ g (z' h)) : Subgroup D where
  carrier := {g | z g = z' g}
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_setOf_eq] at *
    rw [hz, hz', hg, hh]
  one_mem' := by
    have h1 := hz 1 1
    have h2 := hz' 1 1
    simp only [mul_one, map_one, Module.End.one_apply, left_eq_add] at h1 h2
    show z 1 = z' 1
    rw [h1, h2]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_setOf_eq] at *
    have h1 := hz g g⁻¹
    have h2 := hz' g g⁻¹
    have e1 : z 1 = 0 := by
      have := hz 1 1; simpa using this
    have e2 : z' 1 = 0 := by
      have := hz' 1 1; simpa using this
    rw [mul_inv_cancel, e1] at h1
    rw [mul_inv_cancel, e2] at h2
    have : ρ g (z g⁻¹) = ρ g (z' g⁻¹) := by
      rw [hg] at h1
      have := h1.symm.trans h2
      exact add_left_cancel this
    have hinj : Function.Injective (ρ g) := by
      intro a b hab
      have := congrArg (ρ g⁻¹) hab
      simpa [← Module.End.mul_apply, ← map_mul] using this
    exact hinj this

theorem cocycle_eq_of_dense_generators {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] (ρ : Representation k D M)
    {d : ℕ} {x : Fin d → D} (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (z z' : D → M) (hz : ∀ g h, z (g * h) = z g + ρ g (z h))
    (hz' : ∀ g h, z' (g * h) = z' g + ρ g (z' h)) (V : Subgroup D) (hV : IsOpen (V : Set D))
    (hzV : ∀ v ∈ V, z v = z' v) (hxi : ∀ i, z (x i) = z' (x i)) : z = z' := by
  set S := cocycleEqualizer ρ z z' hz hz'
  have hVS : V ≤ S := fun v hv => hzV v hv
  have hSo : IsOpen (S : Set D) := Subgroup.isOpen_mono hVS hV
  have hSc : IsClosed (S : Set D) := Subgroup.isClosed_of_isOpen S hSo
  have hcl : Subgroup.closure (Set.range x) ≤ S := by
    rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hxi i
  have hall : ∀ g, g ∈ S := by
    intro g
    have : closure ((Subgroup.closure (Set.range x) : Subgroup D) : Set D) ⊆ (S : Set D) :=
      closure_minimal hcl hSc
    exact this (hx.closure_eq ▸ Set.mem_univ g)
  funext g; exact hall g

theorem hom_eq {H : Type} [Group H] {d : ℕ} {x : Fin d → D}
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D)) (φ ψ : D →* H)
    (hφ : IsOpen ((φ.ker : Subgroup D) : Set D)) (hψ : IsOpen ((ψ.ker : Subgroup D) : Set D))
    (hxi : ∀ i, φ (x i) = ψ (x i)) : φ = ψ := by
  set S := φ.eqLocus ψ
  have hVS : φ.ker ⊓ ψ.ker ≤ S := by
    intro v hv
    show φ v = ψ v
    rw [hv.1, hv.2]
  have hSo : IsOpen (S : Set D) := Subgroup.isOpen_mono hVS (hφ.inter hψ)
  have hSc : IsClosed (S : Set D) := Subgroup.isClosed_of_isOpen S hSo
  have hcl : Subgroup.closure (Set.range x) ≤ S := by
    rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hxi i
  ext g
  have : closure ((Subgroup.closure (Set.range x) : Subgroup D) : Set D) ⊆ (S : Set D) :=
    closure_minimal hcl hSc
  exact this (hx.closure_eq ▸ Set.mem_univ g)

end SemidirectIntRepresentation
end G
end PadicSections
