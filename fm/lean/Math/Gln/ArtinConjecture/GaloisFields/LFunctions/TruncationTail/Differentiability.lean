import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.Path
import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandExpansion.HolomorphicOperators
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
open MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B)

theorem reg_zero_zP {m m' : ℕ} (ϑ σ : ℝ) (hϑ : 0 < ϑ) (s : Fin m' → ℂ) (v : Fin m → ℂ) (hv : ∀ a, 0 < (v a).re) (ζ : ℂ)
    (h : ∀ j, |(sP σ s ζ j).re| < ϑ / 8) : Reg ϑ 0 (pathIntegrandPoint σ s v ζ) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp only [pathIntegrandPoint, sub_zero]; exact h j
  · simp only [pathIntegrandPoint]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left, Pi.neg_apply, neg_re]
      have := (abs_lt.1 (h j)).2; linarith
    · simp only [Fin.append_right]
      have := hv j
      linarith

theorem scaledPoint_mem_region {m' : ℕ} (ϑ σ θ : ℝ) (hθ : θ < ϑ / 8) (s : Fin m' → ℂ) (hs : ∀ j, |(s j).re - σ| ≤ θ) (ζ : ℂ) :
    Reg ϑ (ζ.re * σ) (sP σ s ζ, -sP σ s ζ) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp only; rw [re_sP]
    have e : (s j).re - (1 - ζ.re) * σ - ζ.re * σ = (s j).re - σ := by ring
    rw [e]; exact lt_of_le_of_lt (hs j) hθ
  · simp only [Pi.neg_apply, neg_re]; rw [re_sP]
    have := abs_le.1 (hs j)
    have e : -((s j).re - (1 - ζ.re) * σ) = -(s j).re + σ - ζ.re * σ := by ring
    rw [e]; linarith

theorem scaledPoint_mem_region_zero {m' : ℕ} (ϑ σ : ℝ) (s : Fin m' → ℂ) (ζ : ℂ) (h : ∀ j, |(sP σ s ζ j).re| < ϑ / 8) :
    Reg ϑ 0 (sP σ s ζ, -sP σ s ζ) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp only [sub_zero]; exact h j
  · simp only [Pi.neg_apply, neg_re]
    have := (abs_lt.1 (h j)).2; linarith

def KGc (b : ℝ) : ℝ := Classical.choose (exists_norm_Gk_le_on_strip b)

theorem norm_kernelEntireNumerator_le (b : ℝ) : 0 ≤ KGc b ∧ ∀ α : ℂ, |α.re| ≤ b → ‖KernelEntireNumerator α‖ ≤ KGc b * (1 + α.im ^ 2)⁻¹ :=
  Classical.choose_spec (exists_norm_Gk_le_on_strip b)

theorem norm_pairFactor_le_exp_tsum (A C : B.P → ℂ) (u : B.P → ℝ) (hu : Summable u) (h : ∀ p, ‖A p‖ * ‖C (bar p)‖ ≤ u p) :
    ‖D A C‖ ≤ Real.exp (∑' p, u p) :=
  (D_gen (B := B) isOpen_univ (fun _ => A) (fun _ => C) (fun p => differentiableOn_const _) u hu
    (fun p _ _ => h p)).2 0 trivial

theorem differentiable_shiftDifference_scaledPoint {m' : ℕ} (π' : Fin m' → B.Form) (σ : ℝ) (s : Fin m' → ℂ) (q : B.P) (hq : 1 ≤ (nm q : ℝ)) :
    Differentiable ℂ (fun ζ => JdW W π' (sP σ s ζ) q) := by
  have h0 : ((nm q : ℕ) : ℂ) ≠ 0 := by
    norm_cast; intro h; rw [h] at hq; norm_num at hq
  unfold JdW
  simp only [Finset.sum_apply, Pi.sub_apply, sh]
  refine Differentiable.fun_sum fun a _ => ?_
  refine Differentiable.sub ?_ ?_
  · exact (differentiable_const _).mul ((differentiable_sP_apply σ s a).neg.neg.const_cpow (Or.inl h0))
  · exact (differentiable_const _).mul ((differentiable_sP_apply σ s a).neg.const_cpow (Or.inl h0))

theorem sh_diff (a : B.P → ℂ) (q : B.P) (hq : 1 ≤ (nm q : ℝ)) : Differentiable ℂ (fun w => sh a w q) := by
  have h0 : ((nm q : ℕ) : ℂ) ≠ 0 := by
    norm_cast; intro h; rw [h] at hq; norm_num at hq
  unfold sh
  exact (differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl h0))

end ArtinGaloisProofs.MeanTailBound
