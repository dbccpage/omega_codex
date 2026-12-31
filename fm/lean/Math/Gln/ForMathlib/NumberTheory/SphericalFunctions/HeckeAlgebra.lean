import Gln.ForMathlib.NumberTheory.SphericalFunctions.Proof.Defs

open MulAction

noncomputable section

namespace Science.SphericalFunctions

variable {G : Type*} [Group G] {H : Subgroup G}

section Functions

variable {M : Type*} {W : G → M}

theorem apply_mul_out (hH : ∀ k ∈ H, ∀ g, W (g * k) = W g) (x y : G) :
    W (x * (y : G ⧸ H).out) = W (x * y) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H y
  rw [hk, ← mul_assoc, hH _ k.2]

theorem apply_out (hH : ∀ k ∈ H, ∀ g, W (g * k) = W g) (y : G) : W (y : G ⧸ H).out = W y := by
  simpa using apply_mul_out hH 1 y

theorem apply_mul_out_smul (hH : ∀ k ∈ H, ∀ g, W (g * k) = W g) (x a : G) (y : G ⧸ H) :
    W (x * (a • y).out) = W (x * a * y.out) := by
  conv_lhs => rw [← y.out_eq]
  exact (apply_mul_out hH x (a * y.out)).trans (by rw [mul_assoc])

theorem heckeOperator_mul_right [AddCommMonoid M] (hH : ∀ k ∈ H, ∀ g, W (g * k) = W g) (a x : G)
    {k : G} (hk : k ∈ H) : heckeOperator H a W (x * k) = heckeOperator H a W x := by
  unfold heckeOperator
  refine finsum_mem_eq_of_bijOn (fun y => k • y) ?_ fun y _ => (apply_mul_out_smul hH x k y).symm
  refine ⟨fun y hy => ?_, (MulAction.injective k).injOn, fun y hy => ⟨k⁻¹ • y, ?_, by simp⟩⟩
  · exact mem_orbit_of_mem_orbit (⟨k, hk⟩ : H) hy
  · exact mem_orbit_of_mem_orbit (⟨k, hk⟩⁻¹ : H) hy

theorem orbit_mul_mul {k k' : G} (hk : k ∈ H) (hk' : k' ∈ H) (g : G) :
    orbit H ((k * g * k' : G) : G ⧸ H) = orbit H (g : G ⧸ H) := by
  rw [QuotientGroup.mk_mul_of_mem _ hk']
  exact orbit_smul (⟨k, hk⟩ : H) (g : G ⧸ H)

end Functions

end Science.SphericalFunctions
