import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthDecomposition.BoundedOperator

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem Polynomial
noncomputable section

def dec_lin {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ} (y : Point CC μ0 r)
    (f : (Fin r → y.Ψ) →L[CC] (Fin r → y.Ψ))
    (hf : ∀ (c : y.Ψ) (w : Fin r → y.Ψ), f (c • w) = c • f w) : Module.End y.Ψ (Fin r → y.Ψ) where
  toFun := f
  map_add' := map_add f
  map_smul' c w := hf c w

theorem dec_main (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (μ0 : ℝ) (r : ℕ) (hG : GradedOrGrowthStatement CC μ0 r) : WeightZeroOneDecomposition CC μ0 r := by
  classical
  intro y Γ μ hμ hμ0 hsep hact
  obtain ⟨-, hsub, hmono, -, hdis⟩ := hG y
  have hdisj : ∀ i j : Γ, i ≠ j → μ < ‖(i : CC) - (j : CC)‖ := fun i j hij =>
    hsep i.1 i.2 j.1 j.2 fun h => hij (Subtype.ext h)
  obtain ⟨e, -, horth, hsum, hcomm, hstab, hrange, -⟩ :=
    (rungeDiscUnion_thm CC Γ (fun i : Γ => (i : CC)) μ hμ hdisj).2.2 (Fin r → y.Ψ) (nablaContinuous y)
      (dec_acts y Γ hμ hact)
  have hR : ∀ (i : Γ) (v : Fin r → y.Ψ), v ∈ Set.range (e i) ↔ v ∈ y.GrowthSpace₂ (i : CC) μ := by
    intro i v
    rw [hrange i v]
    simp only [dec_pow_sh]
    exact Iff.rfl
  have hfix : ∀ (i : Γ) (v : Fin r → y.Ψ), v ∈ Set.range (e i) → e i v = v := by
    rintro i v ⟨u, rfl⟩
    have h := horth i i
    rw [if_pos rfl] at h
    exact congrArg (fun T => T u) h
  have hoff : ∀ (i j : Γ), i ≠ j → ∀ v : Fin r → y.Ψ, e i (e j v) = 0 := by
    intro i j hij v
    have h := horth i j
    rw [if_neg hij] at h
    simpa using congrArg (fun T => T v) h
  have hlin : ∀ (i : Γ) (c : y.Ψ) (w : Fin r → y.Ψ), e i (c • w) = c • e i w := by
    intro i c w
    have hw : c • w = ∑ j : Γ, c • e j w := by
      rw [← Finset.smul_sum, ← ContinuousLinearMap.sum_apply, hsum]; rfl
    have hj : ∀ j : Γ, e i (c • e j w) = if i = j then c • e j w else 0 := by
      intro j
      obtain ⟨W, hW⟩ := hsub j μ hμ0
      have hm : c • e j w ∈ y.GrowthSpace₂ j μ := by
        rw [← hW]; exact W.smul_mem c (by rw [← SetLike.mem_coe, hW]; exact (hR j _).1 ⟨w, rfl⟩)
      obtain ⟨u, hu⟩ := (hR j _).2 hm
      rw [← hu]
      split_ifs with hij
      · subst hij; exact hfix i _ ⟨u, rfl⟩
      · exact hoff i j hij u
    rw [hw, map_sum, Finset.sum_congr rfl fun j _ => hj j]
    simp
  obtain ⟨E, hE⟩ : ∃ E : CC → Module.End y.Ψ (Fin r → y.Ψ),
      ∀ (x : CC) (hx : x ∈ Γ) (w : Fin r → y.Ψ), E x w = e ⟨x, hx⟩ w :=
    ⟨fun x => if hx : x ∈ Γ then dec_lin y (e ⟨x, hx⟩) (hlin ⟨x, hx⟩) else 0,
      fun x hx w => by simp only [dif_pos hx]; rfl⟩
  refine ⟨E, fun w => ?_, fun x hx => ?_⟩
  · calc ∑ x ∈ Γ, E x w = ∑ i : Γ, e i w := by
          rw [← Finset.sum_coe_sort Γ]; exact Finset.sum_congr rfl fun i _ => hE i.1 i.2 w
    _ = w := by rw [← ContinuousLinearMap.sum_apply, hsum]; rfl
  set i : Γ := ⟨x, hx⟩ with hi
  have hEx : ∀ w, E x w = e i w := hE x hx
  refine ⟨fun w => ?_, fun w hw => ?_, fun w => ?_, fun x' lam hle hlt w hw => ?_,
    fun Y hY hst w hw => ?_⟩
  · rw [hEx]; exact (hR i _).1 ⟨w, rfl⟩
  · rw [hEx]; exact hfix i w ((hR i w).2 hw)
  · rw [hEx, hEx]; exact congrArg (fun T => T w) (hcomm i)
  · rw [hEx]
    have hv1 : e i w ∈ y.GrowthSpace₂ x lam :=
      hmono x x μ lam hμ.le hle (by rw [sub_self, norm_zero]; linarith) ((hR i _).1 ⟨w, rfl⟩)
    have hv2 : e i w ∈ y.GrowthSpace₂ x' lam := by
      intro s hs
      obtain ⟨K, hK⟩ := hw s hs
      refine ⟨‖e i‖ * K, fun k => ?_⟩
      have hc : Commute (e i) ((nablaContinuous y - algebraMap CC _ x') ^ k) :=
        ((Commute.sub_right (hcomm i) (Algebra.commutes x' (e i)).symm)).pow_right k
      have h1 := congrArg (fun T => T w) hc.eq
      rw [← dec_pow_sh]
      calc ‖((nablaContinuous y - algebraMap CC _ x') ^ k) (e i w)‖
          = ‖e i (((nablaContinuous y - algebraMap CC _ x') ^ k) w)‖ := congrArg norm h1.symm
        _ ≤ ‖e i‖ * ‖((nablaContinuous y - algebraMap CC _ x') ^ k) w‖ := (e i).le_opNorm _
        _ ≤ ‖e i‖ * (K * s ^ k) := by
            rw [dec_pow_sh]; exact mul_le_mul_of_nonneg_left (hK k) (norm_nonneg _)
        _ = ‖e i‖ * K * s ^ k := by ring
    exact hdis x x' lam (by linarith) hlt _ hv1 hv2
  · rw [hEx]; exact hstab Y hY (fun v hv => hst v hv) i w hw

end
end AbsoluteGrothendieck.DifferentialModuleFamily
