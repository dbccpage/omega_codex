import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.IdempotentImage

noncomputable section

namespace PadicSections
namespace G

open Matrix

theorem mul_weightedSum_eq_smul {E G : Type} [Field E] [Group G] [Fintype G] {r : ℕ}
    (T : G →* Matrix (Fin r) (Fin r) E) (θ : G → E) (hθ : ∀ h k, θ (h * k) = θ h * θ k)
    (k : G) : T k * ∑ h, θ h • T h = θ k⁻¹ • ∑ h, θ h • T h := by
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun h => ?_
  simp only [Equiv.coe_mulLeft, Matrix.mul_smul, ← map_mul, smul_smul]
  rw [← hθ, inv_mul_cancel_left]

theorem weightedSum_mul_weightedSum_eq_zero {E G : Type} [Field E] [Group G] [Fintype G] {r : ℕ}
    (T : G →* Matrix (Fin r) (Fin r) E) (θ θ' : G → E) (hθ : ∀ h k, θ (h * k) = θ h * θ k)
    (c c' : E) (hs : ∑ k, θ' k * θ k⁻¹ = 0) :
    (c' • ∑ h, θ' h • T h) * (c • ∑ h, θ h • T h) = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul]
  simp_rw [Matrix.smul_mul, mul_weightedSum_eq_smul T θ hθ, smul_smul, ← Finset.sum_smul, hs, zero_smul,
    smul_zero]

theorem mulVec_eq_self_on_idempotentRange {E : Type} [Field E] {r : ℕ} (P Q I N : Matrix (Fin r) (Fin r) E)
    (hP : P * P = P) (hQP : Q * P = 0) (hI : I * P = Q * I) (hN : N * P = P * N)
    (hIN : (I + 1) * (N - 1) = 0) (w : IdempotentRange P) : N *ᵥ (w : Fin r → E) = w := by
  set x : Fin r → E := (w : Fin r → E) with hxdef
  have hx : P *ᵥ x = x := idempotentRangeCompression_fix P hP w
  set u := N *ᵥ x - x with hu
  have hPu : P *ᵥ u = u := by
    rw [hu, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← hN, ← Matrix.mulVec_mulVec, hx]
  have hIu : I *ᵥ u = -u := by
    have := congrArg (fun A => A *ᵥ x) hIN
    simp only [Matrix.zero_mulVec] at this
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← hu, Matrix.add_mulVec,
      Matrix.one_mulVec] at this
    exact eq_neg_of_add_eq_zero_left this
  have hQu : Q *ᵥ u = u := by
    have e : I *ᵥ u = Q *ᵥ (I *ᵥ u) := by
      conv_lhs => rw [← hPu]
      rw [Matrix.mulVec_mulVec, hI, ← Matrix.mulVec_mulVec]
    rw [hIu, Matrix.mulVec_neg] at e
    exact (neg_inj.1 e).symm
  have h0 : u = 0 := by
    rw [← hQu, ← hPu, Matrix.mulVec_mulVec, hQP, Matrix.zero_mulVec]
  exact sub_eq_zero.1 h0

theorem idempotent_compression_eq_one {E : Type} [Field E] {r : ℕ} (P Q I N : Matrix (Fin r) (Fin r) E)
    (hP : P * P = P) (hQP : Q * P = 0) (hI : I * P = Q * I) (hN : N * P = P * N)
    (hIN : (I + 1) * (N - 1) = 0) : IdempotentRangeCompression P N = 1 := by
  ext w : 2
  rw [idempotentRangeCompression_apply, mulVec_eq_self_on_idempotentRange P Q I N hP hQP hI hN hIN w, idempotentRangeCompression_fix P hP w]
  rfl

end G
end PadicSections
