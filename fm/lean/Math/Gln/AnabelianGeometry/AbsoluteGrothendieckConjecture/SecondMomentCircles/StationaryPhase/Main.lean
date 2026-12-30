import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.StationaryPhase.OneVariableSum
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.SecondMomentDistributions.StationaryPhase
noncomputable section
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem sum_zmod_val_eq_sum_range₃ {β : Type} [AddCommMonoid β] (m : ℕ) [NeZero m] (G : ℕ → β) :
    ∑ y : ZMod m, G y.val = ∑ k ∈ range m, G k := by
  refine Finset.sum_nbij' (fun y => y.val) (fun k => (k : ZMod m)) ?_ ?_ ?_ ?_ ?_
  · intro y _; simpa using ZMod.val_lt y
  · intro k _; exact Finset.mem_univ _
  · intro y _; exact ZMod.natCast_zmod_val y
  · intro k hk
    exact ZMod.val_cast_of_lt (by simpa using hk)
  · intro y _; rfl

theorem stationaryPhase_holds : StationaryPhaseFourierBound p := by
  intro e lg he hmul hnorm N M α a hN hMN hα ha g hg
  set l := (M + 1) / 2 + 1 with hl_def
  set r := M + 2 - l with hr_def
  have hlr : l + r = M + 2 := by omega
  have hNl : N ≤ l := by omega
  have hl : 2 ≤ l := by omega
  have hM : M ≤ 2 * l - 2 := by omega
  have hprod : ∀ y, g y = ∏ i, logPhaseIndicator e lg N M (α i) (y i) := by
    intro y
    rw [hg y]
    by_cases h : ∀ i, ‖y i - 1‖ ≤ InvPrimePow₂ p N
    · rw [if_pos h, addCharIntegerKernel_sum he]
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold logPhaseIndicator
      rw [if_pos (h i)]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := not_forall.1 h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      unfold logPhaseIndicator
      rw [if_neg hi]
  refine ⟨fun x y hxy => ?_, fun δ c hc => ?_⟩
  · rw [hprod x, hprod y]
    exact Finset.prod_congr rfl fun i _ => h_level he hmul hnorm hN (by omega) (α i) (hxy i)
  have : NeZero (p ^ (M + 2)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have key : c = ∏ i, (((p : ℂ_[p]) ^ (M + 2))⁻¹ *
      ∑ k ∈ range (p ^ (M + 2)), phaseFourierSummand e lg N M (α i) (M + 2) (δ i).val k) := by
    rw [hc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_mul', inv_pow]
    congr 1
    simp_rw [← sum_zmod_val_eq_sum_range₃ (p ^ (M + 2))]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hprod]
    unfold phaseFourierSummand
    rw [Finset.prod_mul_distrib, ← addCharIntegerKernel_sum he, ← Finset.sum_neg_distrib, Finset.sum_div]
  have h1 : ∀ i, ‖((p : ℂ_[p]) ^ (M + 2))⁻¹ *
      ∑ k ∈ range (p ^ (M + 2)), phaseFourierSummand e lg N M (α i) (M + 2) (δ i).val k‖ ≤ (p : ℝ) ^ l := by
    intro i
    have := norm_sum_phaseFourierSummand_le he hmul hnorm hN hNl hl hM hlr.ge (α i) (δ i).val
    rwa [hlr] at this
  refine ⟨?_, fun hc0 i hdiv => hc0 ?_⟩
  · rw [key, norm_prod]
    calc ∏ i, ‖((p : ℂ_[p]) ^ (M + 2))⁻¹ *
          ∑ k ∈ range (p ^ (M + 2)), phaseFourierSummand e lg N M (α i) (M + 2) (δ i).val k‖
        ≤ ∏ _i : Fin 3, (p : ℝ) ^ l :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h1 i
      _ = (p : ℝ) ^ (3 * l) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  · rw [key]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hk₀ : l + (M + 1 - l - a i) + a i = M + 1 := by have := ha i; omega
    have := sum_phaseFourierSummand_eq_zero he hmul hnorm hN hNl hl hM hlr hk₀ (hα i) hdiv
    rw [hlr] at this
    rw [this, mul_zero]

end
end AbsoluteGrothendieck.SecondMomentDistributions.StationaryPhase
