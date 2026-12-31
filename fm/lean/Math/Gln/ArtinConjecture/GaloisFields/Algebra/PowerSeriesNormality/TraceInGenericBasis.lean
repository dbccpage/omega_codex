import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.PowerSeriesExtensionFlat

theorem trace_formula {S T F E : Type} [CommRing S] [CommRing T] [Algebra S T] [Field F] [CommRing E]
    [Algebra F E] {n : ℕ} (b : Module.Basis (Fin n) F E) (g : T →+* E) (ι : S →+* F)
    (hg : ∀ a : S, g (algebraMap S T a) = algebraMap F E (ι a))
    (e : Fin n → T) (hb : ∀ i, b i = g (e i)) (s0 : S) (hs : ι s0 ≠ 0) (C : T → Fin n → S)
    (hC : ∀ t, s0 • t = ∑ k, C t k • e k) (x : T) :
    Algebra.trace F E (g x) = ι (∑ j, C (x * e j) j) / ι s0 := by
  classical
  have hrep : ∀ j, b.equivFun (g x * b j) = fun k => ι (C (x * e j) k) / ι s0 := by
    intro j
    have h1 : g x * b j = b.equivFun.symm (fun k => ι (C (x * e j) k) / ι s0) := by
      rw [Module.Basis.equivFun_symm_apply, hb, ← map_mul]
      have h2 := congrArg g (hC (x * e j))
      rw [Algebra.smul_def, map_mul, hg, map_sum] at h2
      have h3 : g (x * e j) = (ι s0)⁻¹ • ∑ k, g (C (x * e j) k • e k) := by
        rw [← h2, Algebra.smul_def (ι s0)⁻¹, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul]
      rw [h3, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def (C (x * e j) k) (e k), map_mul, hg, hb, Algebra.smul_def (ι (C (x * e j) k) / ι s0),
        div_eq_inv_mul, map_mul]
      rw [Algebra.smul_def]
      ring
    rw [h1, LinearEquiv.apply_symm_apply]
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← Module.Basis.equivFun_apply, hrep j]

end ArtinGaloisProofs.PowerSeriesExtensionFlat
