import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace SplitTraceAdditivity

variable {R M N : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

theorem tr_split (π : M →ₗ[R] N) (hπ : Function.Surjective π) (f : M →ₗ[R] M) (h : N →ₗ[R] N)
    (hc : π ∘ₗ f = h ∘ₗ π) (hf : ∀ x ∈ LinearMap.ker π, f x ∈ LinearMap.ker π) :
    LinearMap.trace R M f = LinearMap.trace R (LinearMap.ker π) (f.restrict hf) + LinearMap.trace R N h := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hs' : ∀ n, π (s n) = n := fun n => LinearMap.congr_fun hs n
  let p : M →ₗ[R] LinearMap.ker π := LinearMap.codRestrict (LinearMap.ker π) (LinearMap.id - s ∘ₗ π)
    (fun m => by simp [hs'])
  have hid : f = (f ∘ₗ (LinearMap.ker π).subtype) ∘ₗ p + (f ∘ₗ s) ∘ₗ π := by
    ext m; simp [p]
  have h1 : p ∘ₗ (f ∘ₗ (LinearMap.ker π).subtype) = f.restrict hf := by
    ext ⟨k, hk⟩
    have hk' : π (f k) = 0 := hf k hk
    simp [p, hk']
  have h2 : π ∘ₗ (f ∘ₗ s) = h := by
    rw [← LinearMap.comp_assoc, hc, LinearMap.comp_assoc, hs, LinearMap.comp_id]
  conv_lhs => rw [hid]
  rw [map_add, LinearMap.trace_comp_comm', h1, LinearMap.trace_comp_comm', h2]

theorem tr_split' (π : M →ₗ[R] N) (hπ : Function.Surjective π) (f : M →ₗ[R] M) (h : N →ₗ[R] N)
    (hc : π ∘ₗ f = h ∘ₗ π) (K : Submodule R M) (hK : ∀ x, x ∈ K ↔ π x = 0) (hf : ∀ x ∈ K, f x ∈ K) :
    LinearMap.trace R M f = LinearMap.trace R K (f.restrict hf) + LinearMap.trace R N h := by
  have e : K = LinearMap.ker π := by ext x; simp [hK]
  subst e
  exact tr_split π hπ f h hc hf

end SplitTraceAdditivity
end G
end PadicSections
