import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing.LevelShiftBound

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem padicComplex_norm_natCast_le_one (k : ℕ) : ‖(k : ℂ_[p])‖ ≤ 1 := by
  rw [← map_natCast (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι k, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]
  exact PadicInt.norm_le_one _

theorem padicComplex_norm_prime_eq_inv₃ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).norm_p

theorem norm_sum_choose_mul_sub_le (w : ℕ → ℂ_[p]) (R : ℝ) (hR : 0 ≤ R) (hw : ∀ j, ‖w j‖ ≤ R) :
    ‖∑ j ∈ Finset.range p, ((p.choose j : ℕ) : ℂ_[p]) * w j - w 0‖ ≤ (p : ℝ)⁻¹ * R := by
  have hp := (Fact.out : p.Prime)
  have h0 : 0 ∈ Finset.range p := Finset.mem_range.2 hp.pos
  have hw0 : ((p.choose 0 : ℕ) : ℂ_[p]) * w 0 = w 0 := by simp
  rw [← hw0, ← Finset.sum_erase_eq_sub h0]
  refine padicComplex_norm_sum_le_of_le _ _ (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hR) fun j hj => ?_
  obtain ⟨hj0, hjp⟩ := Finset.mem_erase.1 hj
  obtain ⟨k, hk⟩ := hp.dvd_choose_self hj0 (Finset.mem_range.1 hjp)
  rw [hk, norm_mul, Nat.cast_mul, norm_mul, padicComplex_norm_prime_eq_inv₃]
  have := padicComplex_norm_natCast_le_one (p := p) k
  calc (p : ℝ)⁻¹ * ‖(k : ℂ_[p])‖ * ‖w j‖ ≤ (p : ℝ)⁻¹ * 1 * R := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left this (inv_nonneg.2 (Nat.cast_nonneg _)))
          (hw j) (norm_nonneg _) (by positivity)
    _ = (p : ℝ)⁻¹ * R := by ring

theorem levelDisplacementBound_mono {H : Subgroup (padicInertiaSubgroup p)} {g : padicInertiaSubgroup p → ℤ_[p]} {γ : padicInertiaSubgroup p} {m : ℕ}
    {t t' : ℝ} (hB : levelDisplacementBound H g γ m t) (htt : t ≤ t') : levelDisplacementBound H g γ m t' :=
  fun x hx hfx => (hB x hx hfx).trans (mul_le_mul_of_nonneg_right htt (norm_nonneg _))

section Lev

variable {H : Subgroup (padicInertiaSubgroup p)} {g : padicInertiaSubgroup p → ℤ_[p]}
  (hadd : ∀ σ ∈ H, ∀ τ ∈ H, g (σ * τ) = g σ + g τ) {γ : padicInertiaSubgroup p} (hγ : γ ∈ H) (hg : g γ = 1)
include hadd hγ hg

theorem levelDisplacementBound_succ {m : ℕ} {t : ℝ} (hB : levelDisplacementBound H g γ m t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    levelDisplacementBound H g γ (m + 1) (max t (p : ℝ)⁻¹) := by
  intro y hy hfy
  have hfy' : isFixedAtHomLevel H g (m + 2) y := hfy
  have huH : γ ^ p ^ m ∈ H := H.pow_mem hγ _
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set c := t ^ ((p : ℝ)⁻¹) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg ht0 _
  have hc1 : c ≤ 1 := Real.rpow_le_one ht0 ht1 (inv_nonneg.2 (Nat.cast_nonneg _))
  set U := DistribMulAction.toAddMonoidEnd (padicInertiaSubgroup p) ℂ_[p] (γ ^ p ^ m) with hU
  set D : AddMonoid.End ℂ_[p] := U - 1 with hD
  have hDz : ∀ z, D z = (γ ^ p ^ m) • z - z := fun z => rfl
  have hDs : ∀ j z, (D ^ (j + 1)) z = D ((D ^ j) z) := fun j z => by rw [pow_succ']; rfl
  have hD0 : (D ^ 0) y = y := by rw [pow_zero]; rfl
  have hDj : ∀ j, isIntegralOverBase ((D ^ j) y) ∧ isFixedAtHomLevel H g (m + 2) ((D ^ j) y) ∧
      ‖(D ^ j) y‖ ≤ c ^ j * ‖y‖ := by
    intro j
    induction j with
    | zero => exact ⟨by rw [hD0]; exact hy, by rw [hD0]; exact hfy', by rw [hD0, pow_zero, one_mul]⟩
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [hDs, hDz]
      refine ⟨IsIntegral.sub (isIntegralOverBase_smul _ h1) h1,
        isFixedAtHomLevel_sub (isFixedAtHomLevel_smul hadd h2 huH) h2, ?_⟩
      calc ‖(γ ^ p ^ m) • (D ^ j) y - (D ^ j) y‖ ≤ c * ‖(D ^ j) y‖ :=
            norm_smul_sub_le_rpow_of_levelDisplacementBound hadd hγ hg hB ht0 h1 h2
        _ ≤ c * (c ^ j * ‖y‖) := mul_le_mul_of_nonneg_left h3 hc0
        _ = c ^ (j + 1) * ‖y‖ := by ring
  have hpow : (γ ^ p ^ (m + 1)) • y =
      ∑ j ∈ Finset.range (p + 1), ((p.choose j : ℕ) : ℂ_[p]) * (D ^ j) y := by
    have h1 : γ ^ p ^ (m + 1) = (γ ^ p ^ m) ^ p := by rw [← pow_mul, pow_succ]
    have h2 : ((γ ^ p ^ m) ^ p) • y = (U ^ p) y := by rw [hU, ← map_pow]; rfl
    have h3 : U = D + 1 := by rw [hD, sub_add_cancel]
    rw [h1, h2, h3, (Commute.one_right D).add_pow]
    refine (AddMonoidHom.finsetSum_apply _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [one_pow, mul_one]
    show (D ^ j) (((p.choose j : ℕ) : AddMonoid.End ℂ_[p]) y) = _
    rw [AddMonoid.End.natCast_apply, map_nsmul, nsmul_eq_mul]
  rw [hpow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  have hsplit : ∑ j ∈ Finset.range p, ((p.choose j : ℕ) : ℂ_[p]) * (D ^ j) y + (D ^ p) y - y =
      (∑ j ∈ Finset.range p, ((p.choose j : ℕ) : ℂ_[p]) * (D ^ j) y - (D ^ 0) y) + (D ^ p) y := by
    rw [hD0]; ring
  rw [hsplit]
  refine padicComplex_norm_add_le_of_le₂ ?_ ?_
  · refine (norm_sum_choose_mul_sub_le (fun j => (D ^ j) y) ‖y‖ (norm_nonneg _) fun j => ?_).trans ?_
    · exact (hDj j).2.2.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc0 hc1))
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · refine (hDj p).2.2.trans ?_
    rw [hc, Real.rpow_inv_natCast_pow ht0 hp0]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

end Lev

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
