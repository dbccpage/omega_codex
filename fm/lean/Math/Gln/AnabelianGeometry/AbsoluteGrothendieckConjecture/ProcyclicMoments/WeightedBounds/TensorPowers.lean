import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Statement
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tens_sum_le {κ : Type*} (s : Finset κ) (x : κ → ℂ_[p]) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : ∀ l ∈ s, ‖x l‖ * a ≤ b) : ‖∑ l ∈ s, x l‖ * a ≤ b := by
  rcases ha.lt_or_eq with ha | ha
  · rw [← le_div_iff₀ ha]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hb ha.le) ?_
    intro l hl; rw [le_div_iff₀ ha]; exact h l hl
  · rw [← ha, mul_zero]; exact hb

theorem lc_sum_apply {X κ : Type*} [TopologicalSpace X] (s : Finset κ)
    (g : κ → LocallyConstant X ℂ_[p]) (x : X) : (∑ J ∈ s, g J) x = ∑ J ∈ s, g J x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LocallyConstant.add_apply, ih]

theorem tensorPower_changeOfBasis_bound : TensorStep p := by
  intro ι _ μ u v A al be q q' c hu hA hbe hv hal hc hS K hK f hf
  classical
  have hJ : ∀ J ∈ Fintype.piFinset (fun _ : ι => Finset.range q'), ∀ l, J l < q' :=
    fun J hJ l => Finset.mem_range.mp (Fintype.mem_piFinset.mp hJ l)
  choose! g hg using hv
  have hfx : f = ∑ J ∈ Fintype.piFinset (fun _ : ι => Finset.range q'),
      (∏ l, A (K l) (J l)) • g J := by
    ext x
    rw [hf x, lc_sum_apply]
    simp only [tens, LocallyConstant.smul_apply, smul_eq_mul]
    rw [Finset.prod_congr rfl (fun l _ => hu (K l) (hK l) (x l)), Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun J hJm => ?_
    rw [hg J (hJ J hJm) x, tens, Finset.prod_mul_distrib]
  rw [hfx, map_sum]
  simp only [map_smul, smul_eq_mul]
  refine tens_sum_le p _ _ (Finset.prod_nonneg fun l _ => hal _) hc fun J hJm => ?_
  rw [norm_mul]
  have h1 := hS J (hJ J hJm) (g J) (hg J (hJ J hJm))
  calc ‖∏ l, A (K l) (J l)‖ * ‖μ (g J)‖ * ∏ l, al (K l)
      = ‖μ (g J)‖ * ∏ l, (‖A (K l) (J l)‖ * al (K l)) := by
        rw [norm_prod, Finset.prod_mul_distrib]; ring
    _ ≤ ‖μ (g J)‖ * ∏ l, be (J l) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun l _ => mul_nonneg (norm_nonneg _) (hal _))
          (fun l _ => hA _ (hK l) _ (hJ J hJm l))) (norm_nonneg _)
    _ ≤ c := h1

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
