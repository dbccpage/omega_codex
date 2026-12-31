import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

theorem linearIndependent_pow_of_transcendental₆ {k L : Type} [Field k] [Field L] [Algebra k L] {x : L}
    (hx : Transcendental k x) : LinearIndependent k (fun n : ℕ => x ^ n) := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map' (aeval x).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx))
  have hf : (fun n : ℕ => x ^ n) = (aeval x).toLinearMap ∘ Polynomial.basisMonomials k := by
    funext n; simp [Polynomial.coe_basisMonomials]
  rw [hf]; exact h

theorem linearIndependent_pow_mul_basis_of_transcendental {k L : Type} [Field k] [Field L] [Algebra k L] {x : L}
    (hx : Transcendental k x) {ι : Type} (e : Module.Basis ι k⟮x⟯ L) :
    LinearIndependent k (fun p : ℕ × ι => x ^ p.1 * e p.2) := by
  have hg : LinearIndependent k (fun n : ℕ => (AdjoinSimple.gen k x) ^ n) := by
    apply LinearIndependent.of_comp (k⟮x⟯.val.toLinearMap)
    have hf : (k⟮x⟯.val.toLinearMap ∘ fun n : ℕ => (AdjoinSimple.gen k x) ^ n) =
        fun n => x ^ n := by funext n; simp
    rw [hf]; exact linearIndependent_pow_of_transcendental₆ hx
  have := linearIndependent_smul hg e.linearIndependent
  have hf : (fun p : ℕ × ι => x ^ p.1 * e p.2) =
      fun p => (AdjoinSimple.gen k x) ^ p.1 • e p.2 := by
    funext p; rw [Algebra.smul_def]; simp
  rw [hf]; exact this

end G
end PadicSections
