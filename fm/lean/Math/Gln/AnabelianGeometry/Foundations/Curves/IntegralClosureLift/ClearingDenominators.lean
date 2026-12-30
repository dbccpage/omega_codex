import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.PowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace IntegralLiftLocalization

open FrobeniusLevelData FunctionFieldCuspElement

variable {X : FrobeniusLevelData}

theorem red_coordinate_mul_cuspPolynomial : X.red (X.Dt.y * X.EvalAtCoordinate X.D0) = X.yD := by
  rw [map_mul]; rfl

theorem coordinate_mul_cuspPolynomial_mem {T : Subalgebra X.Wk X.A} (hyT : X.Dt.y ∈ T) : X.Dt.y * X.EvalAtCoordinate X.D0 ∈ T := by
  refine mul_mem hyT ?_
  have h : X.EvalAtCoordinate X.D0 = Polynomial.aeval X.Dt.y X.D0 := by
    unfold FrobeniusLevelData.EvalAtCoordinate; rw [Polynomial.eval_map_algebraMap]
  rw [h]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hyT) (Polynomial.aeval_mem_adjoin_singleton _ _)

theorem exists_coordinate_mul_cuspPolynomial_pow_mul_mem (hX : X.IsFrobeniusLevelData) (hyD : X.yD ≠ 0) {T : Subalgebra X.Wk X.A} (hyT : X.Dt.y ∈ T)
    (hT : X.red '' (T : Set X.A) = {o | IsIntegral (ReducedCoordinateRing X) o}) (a : X.A) :
    ∃ m : ℕ, (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m * a ∈ T := by
  have hker : RingHom.ker X.red = X.pA := hX.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrange := hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set E := X.Dt.y * X.EvalAtCoordinate X.D0 with hE
  set P : X.A := algebraMap X.Wk X.A X.pk with hP
  have hET : E ∈ T := coordinate_mul_cuspPolynomial_mem hyT
  have hpow : ∀ i : ℕ, X.pA ^ i = Ideal.span {P ^ i} := fun i => by
    unfold FrobeniusLevelData.pA; rw [Ideal.span_singleton_pow]
  have key : ∀ i : ℕ, ∀ a : X.A, ∃ m : ℕ, ∃ r ∈ T, E ^ m * a - r ∈ X.pA ^ i := by
    intro i
    induction i with
    | zero => intro a; exact ⟨0, 0, zero_mem _, by simp⟩
    | succ i ih =>
      intro a
      obtain ⟨m, r, hr, hd⟩ := ih a
      rw [hpow, Ideal.mem_span_singleton'] at hd
      obtain ⟨c, hc⟩ := hd
      have hcr : X.red c ∈ Set.range X.red := ⟨c, rfl⟩
      rw [hrange] at hcr
      obtain ⟨o, ho, n, hon⟩ := hcr
      have ho' : o ∈ X.red '' (T : Set X.A) := by
        rw [hT]; exact (mem_integralClosure_iff _ _).1 ho
      obtain ⟨ot, hot, hoe⟩ := ho'
      have h1 : E ^ n * c - ot ∈ X.pA := by
        rw [← hker, RingHom.mem_ker, map_sub, map_mul, map_pow, red_coordinate_mul_cuspPolynomial, hoe, hon]
        field_simp
        ring
      unfold FrobeniusLevelData.pA at h1
      rw [Ideal.mem_span_singleton'] at h1
      obtain ⟨c', hc'⟩ := h1
      refine ⟨n + m, E ^ n * r + P ^ i * ot,
        add_mem (mul_mem (pow_mem hET n) hr)
          (mul_mem (by rw [hP, ← map_pow]; exact Subalgebra.algebraMap_mem _ _) hot), ?_⟩
      rw [hpow, Ideal.mem_span_singleton']
      refine ⟨c', ?_⟩
      linear_combination E ^ n * hc + P ^ i * hc'
  obtain ⟨m, r, hr, hd⟩ := key X.κ a
  rw [PowerCongruenceModPrime.pIdeal_pow_eq_bot hX, Ideal.mem_bot, sub_eq_zero] at hd
  exact ⟨m, hd ▸ hr⟩

end IntegralLiftLocalization
end Hzk
end G
end PadicSections
