import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RankTwoExample.Basic

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_pmul (a : ℕ) (z : ℤ_[p]) : ‖(p : ℤ_[p]) ^ a * z‖ ≤ InvPrimePow₂ p a := by
  rw [norm_mul, PadicInt.norm_p_pow]
  have h1 := PadicInt.norm_le_one z
  have h2 : (0 : ℝ) ≤ (p : ℝ) ^ (-(a : ℤ)) := (Pn_pos_rankTwo a).le
  show _ ≤ (p : ℝ) ^ (-(a : ℤ))
  nlinarith

theorem plane_proP : ProP p (MultiplicativePadicPlane p) := by
  intro N hN hNn
  have : N.Normal := hNn
  have : Finite (MultiplicativePadicPlane p ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  obtain ⟨M, hM⟩ := exists_ball_subset_of_isOpen N hN
  have hpg : IsPGroup p (MultiplicativePadicPlane p ⧸ N) := by
    intro g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    refine ⟨M, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    apply hM
    intro i
    rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    exact norm_pmul M _
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hpg
  exact ⟨n, hn⟩

theorem continuous_plane_automorphism : Continuous (plφ (p := p)) := by
  show Continuous fun x : MultiplicativePadicPlane p => Multiplicative.ofAdd
    ![Multiplicative.toAdd x 0, Multiplicative.toAdd x 1 + Multiplicative.toAdd x 0]
  refine continuous_ofAdd.comp ?_
  have h0 : Continuous fun x : MultiplicativePadicPlane p => Multiplicative.toAdd x 0 :=
    (continuous_apply 0).comp continuous_toAdd
  have h1 : Continuous fun x : MultiplicativePadicPlane p => Multiplicative.toAdd x 1 :=
    (continuous_apply 1).comp continuous_toAdd
  exact h0.matrixVecCons ((h1.add h0).matrixVecCons continuous_const)

theorem invariant_conj_padicPlane (g : MultiplicativePadicPlane p) : Inv p plQ fun x => g * x * g⁻¹ := by
  intro f f' h
  have : f' = f := LocallyConstant.ext fun x => by
    rw [h]; show f (g * x * g⁻¹) = f x; rw [mul_comm g x, mul_inv_cancel_right]
  rw [this]

theorem plane_translation_pow_preserves_congruence (m : ℕ) : preservesCongruences (p := p) (ι := Fin 2)
    (fun x => Multiplicative.toAdd ((plφ ^ m) (Multiplicative.ofAdd x))) := by
  intro n x y
  have hx := plφ_pow (p := p) m (Multiplicative.ofAdd x)
  have hy := plφ_pow (p := p) m (Multiplicative.ofAdd y)
  simp only [toAdd_ofAdd] at hx hy
  have key : ∀ a b : ℤ_[p], ‖a‖ ≤ InvPrimePow₂ p n → ‖b‖ ≤ InvPrimePow₂ p n → ‖a + (m : ℤ_[p]) * b‖ ≤ InvPrimePow₂ p n := by
    intro a b ha hb
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha ?_)
    rw [norm_mul]
    have h1 : ‖(m : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    have h2 := norm_nonneg b
    nlinarith
  have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
  constructor
  · intro h i
    rcases hi i with rfl | rfl
    · dsimp only
      rw [hx.1, hy.1]; exact h 0
    · dsimp only
      rw [hx.2, hy.2]
      have e : x 1 + (m : ℤ_[p]) * x 0 - (y 1 + (m : ℤ_[p]) * y 0) =
          (x 1 - y 1) + (m : ℤ_[p]) * (x 0 - y 0) := by ring
      rw [e]; exact key _ _ (h 1) (h 0)
  · intro h i
    have h0 : ‖x 0 - y 0‖ ≤ InvPrimePow₂ p n := by
      have := h 0
      dsimp only at this
      rwa [hx.1, hy.1] at this
    rcases hi i with rfl | rfl
    · exact h0
    · have h1 := h 1
      dsimp only at h1
      rw [hx.2, hy.2] at h1
      have e : x 1 - y 1 = (x 1 + (m : ℤ_[p]) * x 0 - (y 1 + (m : ℤ_[p]) * y 0)) +
          (m : ℤ_[p]) * (-(x 0 - y 0)) := by ring
      rw [e]; exact key _ _ h1 (by rw [norm_neg]; exact h0)

theorem rankTwoExample_distribution_inv_pow (m : ℕ) : Inv p plQ (plφ ^ m : MulAut (MultiplicativePadicPlane p)) := by
  intro f g hg
  exact haarDistribution_invariant (p := p) (ι := Fin 2) _ (plane_translation_pow_preserves_congruence m) f g hg

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
