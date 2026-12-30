import Gln.ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.Equivariance
import Gln.ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.HomotopyFormula
import Gln.ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.GrowthBounds
import Gln.ArtinConjecture.GaloisFields.Analysis.ShuffleTriangulation.Main
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.z6seg

theorem ArtinGalois.ConeSegmentHomotopy.segmentHomotopyFormula_holds : ArtinGalois.ConeSegmentHomotopy.SegmentHomotopyFormula := by
  unfold ArtinGalois.ConeSegmentHomotopy.SegmentHomotopyFormula ArtinGalois.Z.ForallSetups
  intro hT K _ _ N X m η hη a
  have eΩ : segΩ X η a = fun z => ∫ t in Set.Ioc (0:ℝ) 1, ig X (η · a) t z := funext (segΩ_eq X η a)
  rw [eΩ]
  exact seg_homotopy X hT.2.2.2.1 (hη.smooth a) (hη.closed a)

theorem ArtinGalois.ConeSegmentHomotopy.segmentHomotopyEquivariant_holds : ArtinGalois.ConeSegmentHomotopy.SegmentHomotopyEquivariant := ArtinGaloisProofs.z6seg.segmentHomotopyEquivariant_proof

theorem ArtinGalois.ConeSegmentHomotopy.segGP_holds : ArtinGalois.ConeSegmentHomotopy.SegmentHomotopyGrowth := by
  unfold ArtinGalois.ConeSegmentHomotopy.SegmentHomotopyGrowth ArtinGalois.Z.ForallSetups
  intro hE K _ _ N X m
  obtain ⟨M0, hM0⟩ := hE K N X (m + 1)
  refine ⟨M0, fun η hη => ?_⟩
  unfold ArtinGalois.ConeSegmentHomotopy.TwoVariableFormGrowth
  intro a x₀ hx₀
  have hA := hη.smooth a
  have hgr : ∀ j : ℕ, ∃ C, ∀ x ∈ X.cone, ‖iteratedFDeriv ℝ j (η · a) x‖ ≤ C * X.sz x ^ (M0 + j) :=
    fun j => hM0 j false η hη a
  have hD := ArtinGalois.Z.dominatedParametricIntegralSmooth_holds
  have hO := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  haveI : CompleteSpace ((X.H × X.H) [⋀^Fin m]→L[ℝ] (X.δ → ℂ)) := by
    exact ContinuousAlternatingMap.instCompleteSpace
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO x₀ hx₀
  have hcb : Metric.closedBall x₀ (r / 2) ⊆ X.cone :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hKc := isCompact_closedBall x₀ (r / 2)
  have hev : ∀ᶠ x in nhds x₀, x ∈ Metric.closedBall x₀ (r / 2) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds x₀ (half_pos hr)) Metric.ball_subset_closedBall
  have eΩ : segΩ X η a = fun z => ∫ t in Set.Ioc (0:ℝ) 1, ig X (η · a) t z := funext (segΩ_eq X η a)
  constructor
  · intro k
    obtain ⟨C, hC⟩ := Qb X hA hgr hKc hcb k
    refine ⟨C, k + 1, ?_⟩
    filter_upwards [hev] with x hx
    intro x' hx'
    rw [eΩ]
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0:ℝ) 1)),
        ContDiffOn ℝ ∞ (fun y => ig X (η · a) t (y, x')) X.cone := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (ig_partial_iteratedFDeriv_bound X hA hx' (Set.Ioc_subset_Icc_self ht)).1
    have h2 : ∀ y ∈ X.cone, AEStronglyMeasurable (fun t => ig X (η · a) t (y, x'))
        (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
      fun y hy => (homotopy_integrand_integrable X hA.continuousOn (show (y, x') ∈ X.cone ×ˢ X.cone from ⟨hy, hx'⟩)).aestronglyMeasurable
    have h3 : ∀ y₀ ∈ X.cone, ∀ j : ℕ, ∃ b : ℝ → ℝ, Integrable b (volume.restrict (Set.Ioc (0:ℝ) 1)) ∧
        ∀ᶠ y in nhds y₀, ∀ᵐ t ∂(volume.restrict (Set.Ioc (0:ℝ) 1)),
          ‖iteratedFDeriv ℝ j (fun y => ig X (η · a) t (y, x')) y‖ ≤ b t := by
      intro y₀ hy₀ j
      obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.1 hO y₀ hy₀
      have hcb' : Metric.closedBall y₀ (r' / 2) ⊆ X.cone :=
        (Metric.closedBall_subset_ball (by linarith)).trans hball'
      obtain ⟨C', hC'⟩ := Qb X hA hgr (isCompact_closedBall y₀ (r' / 2)) hcb' j
      refine ⟨fun _ => C' * X.sz x' ^ M0 * (1 + ‖x'‖) ^ (j + 1), integrable_const _, ?_⟩
      filter_upwards [Metric.ball_mem_nhds y₀ (half_pos hr')] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hC' y (Metric.ball_subset_closedBall hy) x' hx' t (Set.Ioc_subset_Icc_self ht)
    have hb := dom_bound hD k hO (volume.restrict (Set.Ioc (0:ℝ) 1)) (fun y t => ig X (η · a) t (y, x')) h1 h2 h3
      x (hcb hx) (fun _ => C * X.sz x' ^ M0 * (1 + ‖x'‖) ^ (k + 1)) (integrable_const _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hC x hx x' hx' t (Set.Ioc_subset_Icc_self ht))
    refine hb.trans (le_of_eq ?_)
    simp [Real.volume_Ioc]
  · obtain ⟨C, hC⟩ := norm_iteratedFDeriv_one_homotopy_integrand_le X hA hgr hKc hcb
    refine ⟨C, 1, ?_⟩
    filter_upwards [hev] with x hx
    intro x' hx'
    rw [eΩ]
    have hO2 : IsOpen (X.cone ×ˢ X.cone) := hO.prod hO
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0:ℝ) 1)),
        ContDiffOn ℝ ∞ (fun z => ig X (η · a) t z) (X.cone ×ˢ X.cone) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (ig_iteratedFDeriv_bound X hA (Set.Ioc_subset_Icc_self ht)).1
    have h2 : ∀ z ∈ X.cone ×ˢ X.cone, AEStronglyMeasurable (fun t => ig X (η · a) t z)
        (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
      fun z hz => (homotopy_integrand_integrable X hA.continuousOn hz).aestronglyMeasurable
    have hb := dom_bound hD 1 hO2 (volume.restrict (Set.Ioc (0:ℝ) 1)) (fun z t => ig X (η · a) t z) h1 h2
      (dom_full X hA) (x, x') ⟨hcb hx, hx'⟩ (fun _ => C * X.sz x' ^ (M0 + 1) * (1 + ‖x'‖)) (integrable_const _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hC x hx x' hx' t (Set.Ioc_subset_Icc_self ht))
    refine hb.trans (le_of_eq ?_)
    simp [Real.volume_Ioc]
