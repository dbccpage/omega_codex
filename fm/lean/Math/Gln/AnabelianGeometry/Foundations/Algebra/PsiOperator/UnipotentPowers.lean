import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.PrimePowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace OneAddPowMem

theorem one_add_pow {Q : Type} [CommRing Q] (p : ℕ) (ε : Q) (a : ℕ) (he : ε ^ a = 0)
    (hp : (p : Q) ^ a = 0) : ∀ N, 2 * a ≤ N + 1 → (1 + ε) ^ (p ^ N) = 1 := by
  intro N hN
  set I : Ideal Q := Ideal.span {ε} ⊔ Ideal.span {(p : Q)} with hI
  have h1 : (1 + ε) - 1 ∈ I := by
    rw [add_sub_cancel_left]; exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  have h2 : (p : Q) ∈ I := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have h3 := SubPowIdealMem.sub_pow_mem I h2 h1 N
  have h4 : I ^ (N + 1) = ⊥ := by
    refine le_bot_iff.1 ((Ideal.pow_le_pow_right hN).trans ?_)
    rw [two_mul]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans ?_
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, he, hp, Ideal.span_singleton_eq_bot.2 rfl,
      bot_sup_eq]
  rw [h4, one_pow, Ideal.mem_bot, sub_eq_zero] at h3
  exact h3

theorem one_add_pow_mem {Q : Type} [CommRing Q] (p : ℕ) (ε : Q) (I J : Ideal Q) (b c : ℕ)
    (he : ε ^ b ∈ I) (hp : (p : Q) ∈ I) (hIJ : I ^ c ≤ J) :
    ∃ N0, ∀ N, N0 ≤ N → (1 + ε) ^ (p ^ N) - 1 ∈ J := by
  refine ⟨2 * (b * c + c), fun N hN => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_add, map_one, sub_eq_zero]
  apply one_add_pow p _ (b * c + c)
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_add, pow_mul]
    exact Ideal.mul_mem_right _ _ (hIJ (Ideal.pow_mem_pow he c))
  · rw [← map_natCast (Ideal.Quotient.mk J), ← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_add]
    exact Ideal.mul_mem_left _ _ (hIJ (Ideal.pow_mem_pow hp c))
  · omega

end OneAddPowMem
end Hzk
end G
end PadicSections
