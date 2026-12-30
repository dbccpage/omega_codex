import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LiftConstantModulo

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem b_sig_symm {h n : ℕ} (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (r : levelGroupRing p h n) :
    groupRingTwist₂ p A (groupRingTwist₂ p A.symm r) = r := by
  induction r using AddMonoidAlgebra.induction_on with
  | of m =>
    simp only [AddMonoidAlgebra.of_apply]
    rw [s2_sig_single, s2_sig_single, AddEquiv.apply_symm_apply]
  | add x y hx hy =>
    rw [← s2_sigR_apply p A.symm, map_add, s2_sigR_apply, s2_sigR_apply,
      ← s2_sigR_apply p A, map_add, s2_sigR_apply, s2_sigR_apply, hx, hy]
  | smul c x hx =>
    rw [s2_sig_smul, s2_sig_smul, hx]

theorem b_card_Q {h n : ℕ} :
    (Fintype.card (levelQuotientGroup₂ p h n) : ℤ_[p]) = (p : ℤ_[p]) ^ (n * h) := by
  simp [levelQuotientGroup₂, ZMod.card, pow_mul]

theorem b_fix {h n r : ℕ} (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (ρ : Fin r → levelGroupRing p h n)
    (hρ0 : ∀ i, groupRingAug p (ρ i) = 0)
    (hρ : ∀ s : levelGroupRing p h n, groupRingAug p s = 0 → ∃ u : Fin r → levelGroupRing p h n, groupRingDot₂ p u ρ = s)
    (U : Fin r → Fin r → levelGroupRing p h n) (y : levelGroupRing p h n)
    (hy : ∀ j, ∑ i, groupRingTwist₂ p A (ρ i) * U i j = y * ρ j) (E0 : ℤ_[p])
    (hE : PadicInt.toZModPow (n * h) (groupRingAug p y) = PadicInt.toZModPow (n * h) E0) :
    ∃ l : Fin r → levelGroupRing p h n, ∀ j, ∑ i, groupRingTwist₂ p A (ρ i) * (U i j + l i * ρ j) = E0 • ρ j := by
  have hdiv : groupRingAug p y - E0 ∈ Ideal.span {(p : ℤ_[p]) ^ (n * h)} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hE, sub_self]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hdiv
  let W : levelGroupRing p h n := E0 • (1 : levelGroupRing p h n) - y + t • groupRingNormElement p
  have hW : groupRingAug p W = 0 := by
    show groupRingAug p (E0 • (1 : levelGroupRing p h n) - y + t • groupRingNormElement p) = 0
    rw [s2_aug_add, s2_aug_sub, s2_aug_smul, s2_aug_smul, s2_aug_one, aug_NQ_eq_card,
      b_card_Q]
    linear_combination -ht
  obtain ⟨u, hu⟩ := hρ (groupRingTwist₂ p A.symm W) (by rw [s2_aug_sig, hW])
  refine ⟨fun i => groupRingTwist₂ p A (u i), fun j => ?_⟩
  have hsum : ∑ i, groupRingTwist₂ p A (ρ i) * groupRingTwist₂ p A (u i) = W := by
    rw [← b_sig_symm p A W, ← hu, groupRingDot₂, ← s2_sigR_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, s2_sigR_apply, s2_sigR_apply, mul_comm]
  have hN : groupRingNormElement p * ρ j = 0 := by
    rw [mul_comm, mul_NQ_eq_aug_smul, hρ0, zero_smul]
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
  rw [← Finset.sum_mul, hsum, hy]
  show y * ρ j + (E0 • (1 : levelGroupRing p h n) - y + t • groupRingNormElement p) * ρ j = E0 • ρ j
  rw [add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hN, smul_zero]
  abel

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
