import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.RingMapValues

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem norm_primitiveRoot_prime_pow_eq_one {η : ℂ_[p]} (hη : IsPrimitiveRoot η (p ^ (k + 1))) : ‖η‖ = 1 :=
  norm_root_one (pow_ne_zero _ hp.out.ne_zero) hη.pow_eq_one

variable (k) in
def thetaUnitBall (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) : cyclotomicWittRing p k →+* unitBallSubring ℂ_[p] :=
  cyclotomicWittLift (WittVector.fontaineTheta (unitBallSubring ℂ_[p]) p) ⟨η, (norm_primitiveRoot_prime_pow_eq_one hη).le⟩ (by
    apply Subtype.val_injective
    have h := hη.isRoot_cyclotomic (pow_pos hp.out.pos (k + 1))
    rw [IsRoot.def, ← map_cyclotomic (p ^ (k + 1)) (unitBallSubring ℂ_[p]).subtype, ← eval₂_eq_eval_map]
      at h
    rw [← Subring.coe_subtype, ← eval₂_at_apply]
    simpa using h)

theorem norm_cyclotomicWittTheta_le_one (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) (a : cyclotomicWittRing p k) :
    ‖cyclotomicWittTheta k η hη a‖ ≤ 1 := by
  have h : cyclotomicWittTheta k η hη = (unitBallSubring ℂ_[p]).subtype.comp (thetaUnitBall k η hη) := by
    refine cyclotomicWitt_ringHom_ext (fun x => ?_) ?_
    · rw [cyclotomicWittTheta_of, RingHom.comp_apply, thetaUnitBall, cyclotomicWittLift_of]; rfl
    · rw [cyclotomicWittTheta_root, RingHom.comp_apply, thetaUnitBall, cyclotomicWittLift_root]; rfl
  rw [h]
  exact (thetaUnitBall k η hη a).2

theorem norm_primitiveRoot_sub_one_le {η η' : ℂ_[p]} (hη : IsPrimitiveRoot η (p ^ (k + 1)))
    (hη' : IsPrimitiveRoot η' (p ^ (k + 1))) : ‖η' - 1‖ ≤ ‖η - 1‖ := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨i, -, rfl⟩ := hη.eq_pow_of_pow_eq_one hη'.pow_eq_one
  rw [norm_sub_rev, norm_sub_rev η]
  exact norm_one_sub_pow_le_norm_one_sub (norm_primitiveRoot_prime_pow_eq_one hη).le i

theorem norm_primitiveRoot_sub_one_lt_one {η : ℂ_[p]} (hη : IsPrimitiveRoot η (p ^ (k + 1))) : ‖η - 1‖ < 1 := by
  have hprod : ∏ μ ∈ primitiveRoots (p ^ (k + 1)) ℂ_[p], (1 - μ) = (p : ℂ_[p]) := by
    have h := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hη)
    rw [eval_one_cyclotomic_prime_pow, eval_prod] at h
    simpa using h.symm
  have hnorm : ∀ μ ∈ primitiveRoots (p ^ (k + 1)) ℂ_[p], ‖1 - μ‖ = ‖η - 1‖ := by
    intro μ hμ
    rw [mem_primitiveRoots (pow_pos hp.out.pos _)] at hμ
    rw [norm_sub_rev]
    exact le_antisymm (norm_primitiveRoot_sub_one_le hη hμ) (norm_primitiveRoot_sub_one_le hμ hη)
  have h := congrArg norm hprod
  rw [norm_prod, Finset.prod_congr rfl hnorm, Finset.prod_const, hη.card_primitiveRoots] at h
  refine lt_of_not_ge fun hc => ?_
  have h1 := one_le_pow₀ (n := Nat.totient (p ^ (k + 1))) hc
  rw [h] at h1
  exact absurd (padicComplex_norm_prime_lt_one₄ p) (not_lt.2 h1)

theorem primitiveRoot_sub_one_ne_zero_norm_lt_one_norm_eq (η η' : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1)))
    (hη' : IsPrimitiveRoot η' (p ^ (k + 1))) :
    η - 1 ≠ 0 ∧ ‖η - 1‖ < 1 ∧ ‖η' - 1‖ = ‖η - 1‖ :=
  ⟨sub_ne_zero.2 (hη.ne_one (Nat.one_lt_pow (Nat.succ_ne_zero k) hp.out.one_lt)),
    norm_primitiveRoot_sub_one_lt_one hη, le_antisymm (norm_primitiveRoot_sub_one_le hη hη') (norm_primitiveRoot_sub_one_le hη' hη)⟩

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
