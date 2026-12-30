import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Model.LayerSummation

open ValuedModule RankModule MetricLattice Filter Topology MeasureTheory Discrete Gaussian
open scoped NNReal CatZeroCone

noncomputable section

namespace ExactProducts

theorem val_le_of_layers {L : Type*} [CompleteMetricLattice L] (mass : val (⊤ : L) = 1)
    (A : RealFiltration L) (B : ℝ → L) {C : L} {k c h D : ℝ}
    (tails : ∀ r, |layerCakeIntegrand val A.step r| ≤ Real.exp (D - |r|))
    (int : Integrable fun a => Real.exp a * val (A.step a))
    (indep : ∀ a b, val (A.step a ⊓ B b) = val (A.step a) * val (B b))
    (bound : ∀ b, val (B b) ≤ k * Real.exp (-b)) (le : ∀ a, C ≤ A.step a ⊔ B (c - a))
    (hh : 0 < h) :
    val C ≤ k * (Real.exp h * ∫ a, Real.exp a * val (A.step a)) * Real.exp (-c) := by
  have nonneg (X : L) : 0 ≤ val X := CompleteMetricLattice.val_nonneg X
  have hk : 0 ≤ k := by simpa using (nonneg _).trans (bound 0)
  have anti : Antitone fun a => val (A.step a) := val_mono.comp_antitone A.antitone_step
  have small : Tendsto (fun r : ℝ => Real.exp (D - r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ D tendsto_neg_atTop_atBot)
  have layer (a) : val (C ⊓ A.step a) - val (C ⊓ A.step (a + h)) ≤
      k * Real.exp (h - c) * Real.exp a * (val (A.step a) - val (A.step (a + h))) := by
    have below : A.step (a + h) ≤ A.step a := A.antitone_step (by linarith)
    have modular : C ⊓ A.step a ≤ A.step a ⊓ B (c - (a + h)) ⊔ A.step (a + h) := by
      rw [sup_comm, inf_comm (A.step a), ← sup_inf_assoc_of_le _ below]
      exact inf_le_inf_right _ (le _)
    have exps : Real.exp (-(c - (a + h))) = Real.exp (h - c) * Real.exp a := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc _ = relVal (C ⊓ A.step a) (A.step (a + h)) := by
          rw [relVal, inf_assoc, inf_eq_right.2 below]
      _ ≤ relVal (A.step a ⊓ B (c - (a + h)) ⊔ A.step (a + h)) (A.step (a + h)) :=
          relVal_mono modular le_rfl
      _ = (val (A.step a) - val (A.step (a + h))) * val (B (c - (a + h))) := by
          rw [relVal_sup_eq_of_le le_rfl, relVal, inf_right_comm, inf_eq_right.2 below, indep,
            indep, sub_mul]
      _ ≤ (val (A.step a) - val (A.step (a + h))) * (k * Real.exp (-(c - (a + h)))) :=
          mul_le_mul_of_nonneg_left (bound _) (sub_nonneg.2 (val_mono below))
      _ = _ := by
          rw [exps]
          ring
  have top : Tendsto (fun a => val (C ⊓ A.step a)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun a => nonneg _) ?_ (small.comp tendsto_abs_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0] with a pos
    have tail := tails a
    rw [abs_layerCakeIntegrand_val, if_neg pos.not_ge, relVal, inf_bot_eq,
      CompleteMetricLattice.val_bot, sub_zero] at tail
    exact (val_mono inf_le_right).trans tail
  have rest : Tendsto (fun a => relVal C (A.step a)) atBot (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun a => relVal_nonneg ..) ?_
      (small.comp tendsto_abs_atBot_atTop)
    filter_upwards [eventually_le_atBot 0] with a nonpos
    have tail := tails a
    rw [abs_layerCakeIntegrand_val, if_pos nonpos] at tail
    exact (relVal_mono le_top le_rfl).trans tail
  have bot : Tendsto (fun a => val (C ⊓ A.step a)) atBot (𝓝 (val C)) := by
    simpa [relVal] using rest.const_sub (val C)
  refine (le_mul_integral_of_layers anti (fun a => nonneg _)
    (fun a => (val_mono le_top).trans_eq mass) int hh (by positivity) layer bot top).trans_eq ?_
  rw [sub_eq_add_neg, Real.exp_add]
  ring

end ExactProducts
