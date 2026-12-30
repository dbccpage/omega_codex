import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

namespace Abel.WeylCauchyKernel.Gluing

theorem contDiff_mul_of_tsupport_subset {χ g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiff ℝ ∞ (fun z => χ z * g z) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ U
  · exact hχ.contDiffAt.mul ((hg z hz).contDiffAt (hU.mem_nhds hz))
  · have hz' : z ∉ tsupport χ := fun h => hz (hs h)
    have hev : (fun z => χ z * g z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem exists_smooth_of_locally {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hloc : ∀ z ∈ U, ∃ r > 0, ∃ h : ℂ → ℂ, ContDiffOn ℝ ∞ h (ball z r) ∧
      h =ᵐ[volume.restrict (ball z r)] f ∧ ∀ y ∈ ball z r, dzBar h y = g y) :
    ∃ f' : ℂ → ℂ, ContDiffOn ℝ ∞ f' U ∧ f' =ᵐ[volume.restrict U] f ∧ ∀ z ∈ U, dzBar f' z = g z := by
  classical
  choose! r hr h hh using hloc
  have hagree : ∀ z ∈ U, ∀ y ∈ U, EqOn (h z) (h y) (ball z (r z) ∩ ball y (r y)) := by
    intro z hz y hy
    have h1 : h z =ᵐ[volume.restrict (ball z (r z) ∩ ball y (r y))] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hh z hz).2.1
    have h2 : h y =ᵐ[volume.restrict (ball z (r z) ∩ ball y (r y))] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hh y hy).2.1
    exact Measure.eqOn_open_of_ae_eq (h1.trans h2.symm) (isOpen_ball.inter isOpen_ball)
      ((hh z hz).1.continuousOn.mono inter_subset_left)
      ((hh y hy).1.continuousOn.mono inter_subset_right)
  set f' : ℂ → ℂ := fun y => if y ∈ U then h y y else f y with hf'
  have hloc' : ∀ z ∈ U, EqOn f' (h z) (ball z (r z) ∩ U) := by
    intro z hz y hy
    simp only [f', hy.2, ↓reduceIte]
    exact (hagree z hz y hy.2 ⟨hy.1, mem_ball_self (hr y hy.2)⟩).symm
  have hev : ∀ y ∈ U, f' =ᶠ[𝓝 y] h y := fun y hy =>
    Filter.eventuallyEq_of_mem (inter_mem (ball_mem_nhds y (hr y hy)) (hU.mem_nhds hy)) (hloc' y hy)
  refine ⟨f', fun y hy => ?_, ?_, fun y hy => ?_⟩
  · have hc : ContDiffAt ℝ ∞ (h y) y := (hh y hy).1.contDiffAt (ball_mem_nhds y (hr y hy))
    exact (hc.congr_of_eventuallyEq (hev y hy)).contDiffWithinAt
  · have hcov : U = ⋃ i : U, ball (i : ℂ) (r i) ∩ U := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, Subtype.exists, exists_prop]
      exact ⟨fun hy => ⟨y, hy, mem_ball_self (hr y hy), hy⟩, fun ⟨_, _, _, hy⟩ => hy⟩
    obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun i : U => ball (i : ℂ) (r i) ∩ U) fun i => isOpen_ball.inter hU
    have hae : ∀ᵐ x ∂volume.restrict (⋃ i ∈ T, ball (i : ℂ) (r i) ∩ U), f' x = f x := by
      refine (ae_restrict_biUnion_iff _ hT _).2 fun i _ => ?_
      filter_upwards [ae_restrict_mem (measurableSet_ball.inter hU.measurableSet),
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (hh i i.2).2.1] with x hx hx'
      rw [hloc' i i.2 hx]
      exact hx'
    rw [hTU, ← hcov] at hae
    exact hae
  · rw [dzBar_congr (hev y hy)]
    exact (hh y hy).2.2 y (mem_ball_self (hr y hy))

end Abel.WeylCauchyKernel.Gluing

end AbcNumberFields.Torelli
