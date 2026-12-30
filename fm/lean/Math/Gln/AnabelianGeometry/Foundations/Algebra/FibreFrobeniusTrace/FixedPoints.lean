import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.Hensel

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsFix

open Polynomial HenselLiftingFibre

variable {R L : Type} [CommRing R] [Field L] (ρ : R →+* L) (κ : ℕ)
  (hI : (RingHom.ker ρ) ^ κ = ⊥) (G : R[X])
  (hG' : IsUnit (aeval (AdjoinRoot.root G) (derivative G)))

include hG' in
theorem der_at (x : AdjoinRoot G →ₐ[R] R) : IsUnit ((derivative G).eval (x (AdjoinRoot.root G))) := by
  have := hG'.map x
  rwa [← Polynomial.aeval_algHom_apply, aeval_def, Algebra.algebraMap_self, eval₂_id] at this

theorem root_at (x : AdjoinRoot G →ₐ[R] R) : G.IsRoot (x (AdjoinRoot.root G)) := by
  have := AdjoinRoot.aeval_algHom_eq_zero G x
  rwa [aeval_def, Algebra.algebraMap_self, eval₂_id] at this

include hI hG' in
theorem fix_inj (x x' : AdjoinRoot G →ₐ[R] R)
    (h : ρ (x (AdjoinRoot.root G)) = ρ (x' (AdjoinRoot.root G))) : x = x' := by
  have hm : x' (AdjoinRoot.root G) - x (AdjoinRoot.root G) ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  have := hensel_isRoot_unique (RingHom.ker ρ) κ hI G _ _ (root_at G x) (root_at G x') hm (der_at G hG' x)
  exact AdjoinRoot.algHom_ext this.symm

variable (N : ℕ) (p0 : R) (hp0 : ρ p0 = 0) (φ : AdjoinRoot G ≃ₐ[R] AdjoinRoot G)
  (hφ : ∃ c, φ (AdjoinRoot.root G) - AdjoinRoot.root G ^ N = algebraMap R _ p0 * c)

include hp0 hφ in
theorem val_phi (x : AdjoinRoot G →ₐ[R] R) :
    ρ (x (φ (AdjoinRoot.root G))) = ρ (x (AdjoinRoot.root G)) ^ N := by
  obtain ⟨c, hc⟩ := hφ
  have h2 : φ (AdjoinRoot.root G) = AdjoinRoot.root G ^ N + algebraMap R _ p0 * c := by
    rw [← hc]; ring
  rw [h2, map_add, map_pow, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    map_add, map_pow, map_mul, hp0, zero_mul, add_zero]

include hp0 hφ in
theorem fix_val (x : AdjoinRoot G →ₐ[R] R) (hx : x.comp φ.toAlgHom = x) :
    ρ (x (AdjoinRoot.root G)) ^ N = ρ (x (AdjoinRoot.root G)) := by
  have h1 : x (φ (AdjoinRoot.root G)) = x (AdjoinRoot.root G) :=
    congrArg (fun f => f (AdjoinRoot.root G)) hx
  rw [← val_phi ρ G N p0 hp0 φ hφ x, h1]

include hI hG' hp0 hφ in
theorem fix_exists (hu : ∀ r, ρ r ≠ 0 → IsUnit r) (hGm : G.Monic) (a0 : R)
    (h0 : ρ (G.eval a0) = 0) (hN : ρ a0 ^ N = ρ a0) (hd : ρ ((derivative G).eval a0) ≠ 0) :
    ∃ x : AdjoinRoot G →ₐ[R] R, x.comp φ.toAlgHom = x ∧ ρ (x (AdjoinRoot.root G)) = ρ a0 := by
  obtain ⟨t, ht, hta⟩ := hensel_exists_isRoot_sub_mem (RingHom.ker ρ) κ hI G hGm a0 (RingHom.mem_ker.2 h0) (hu _ hd)
  have hta' : ρ t = ρ a0 := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hta
    exact hta
  let x : AdjoinRoot G →ₐ[R] R := AdjoinRoot.liftAlgHom G (Algebra.ofId R R) t (by simpa using ht)
  have hx : x (AdjoinRoot.root G) = t := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine ⟨x, ?_, by rw [hx, hta']⟩
  apply AdjoinRoot.algHom_ext
  change x (φ (AdjoinRoot.root G)) = x (AdjoinRoot.root G)
  have hv := val_phi ρ G N p0 hp0 φ hφ x
  rw [hx, hta', hN] at hv
  have hm : x (φ (AdjoinRoot.root G)) - t ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker, map_sub, hv, hta', sub_self]
  have hroot : G.IsRoot (x (φ (AdjoinRoot.root G))) := by
    have := root_at G (x.comp φ.toAlgHom)
    exact this
  have hdt : IsUnit ((derivative G).eval t) := by
    have := der_at G hG' x
    rwa [hx] at this
  rw [hx]
  exact hensel_isRoot_unique (RingHom.ker ρ) κ hI G t _ ht hroot hm hdt

end FibPtsFix
end G
end PadicSections
