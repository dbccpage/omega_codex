import Gln.ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.DominatedDerivatives
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6seg
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
section gen
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

lemma norm_compContinuousLinearMap_segment_le {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (φ : X.H [⋀^Fin m]→L[ℝ] F) :
    ‖ContinuousAlternatingMap.compContinuousLinearMapCLM (SegmentInterpolationMap X t) φ‖ ≤ 1 * ‖φ‖ := by
  have h := φ.norm_compContinuousLinearMap_le (SegmentInterpolationMap X t)
  have h1 : ‖SegmentInterpolationMap X t‖ ^ Fintype.card (Fin m) ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_Lt_le X ht)
  calc _ = ‖φ.compContinuousLinearMap (SegmentInterpolationMap X t)‖ := rfl
    _ ≤ ‖φ‖ * ‖SegmentInterpolationMap X t‖ ^ Fintype.card (Fin m) := h
    _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = 1 * ‖φ‖ := by ring

lemma ig_eq_compContinuousLinearMapCLM_curryLeft (A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F) (t : ℝ) :
    (fun z => ig X A t z) = fun z => ContinuousAlternatingMap.compContinuousLinearMapCLM (SegmentInterpolationMap X t)
      ((A (SegmentInterpolationMap X t z)).curryLeft (FstSubSnd X z + 0)) := by
  funext z; simp only [add_zero]; rfl

lemma ig_iteratedFDeriv_bound {A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F} (hA : ContDiffOn ℝ ∞ A X.cone) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ContDiffOn ℝ ∞ (fun z => ig X A t z) (X.cone ×ˢ X.cone) ∧
    ∀ z ∈ X.cone ×ˢ X.cone, ∀ k : ℕ, ‖iteratedFDeriv ℝ k (fun z => ig X A t z) z‖ ≤
      1 * (‖iteratedFDeriv ℝ k A (SegmentInterpolationMap X t z)‖ * ‖SegmentInterpolationMap X t‖ ^ k * ‖FstSubSnd X z + 0‖ +
        k * (‖iteratedFDeriv ℝ (k - 1) A (SegmentInterpolationMap X t z)‖ * ‖SegmentInterpolationMap X t‖ ^ (k - 1) * ‖FstSubSnd X‖)) := by
  rw [ig_eq_compContinuousLinearMapCLM_curryLeft]
  exact norm_iteratedFDeriv_contraction_le (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hA (SegmentInterpolationMap X t) (FstSubSnd X) 0 _ zero_le_one (norm_compContinuousLinearMap_segment_le X ht)
    ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)) (fun z hz => Lt_mem X hz ht)

lemma iter_cont {A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F} (hA : ContDiffOn ℝ ∞ A X.cone) (j : ℕ) :
    ContinuousOn (fun y => iteratedFDeriv ℝ j A y) X.cone :=
  (hA.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).uniqueDiffOn).congr
    fun y hy => (iteratedFDerivWithin_of_isOpen j (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hy).symm

lemma dom_full {A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F} (hA : ContDiffOn ℝ ∞ A X.cone) :
    ∀ z₀ ∈ X.cone ×ˢ X.cone, ∀ k : ℕ, ∃ b : ℝ → ℝ, Integrable b (volume.restrict (Set.Ioc (0:ℝ) 1)) ∧
      ∀ᶠ z in nhds z₀, ∀ᵐ t ∂(volume.restrict (Set.Ioc (0:ℝ) 1)),
        ‖iteratedFDeriv ℝ k (fun z => ig X A t z) z‖ ≤ b t := by
  intro z₀ hz₀ k
  have hO : IsOpen (X.cone ×ˢ X.cone) := (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO z₀ hz₀
  have hcb : Metric.closedBall z₀ (r / 2) ⊆ X.cone ×ˢ X.cone :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨S, hSd⟩ : ∃ S : Set X.H, S = (fun p : ℝ × (X.H × X.H) => SegmentInterpolationMap X p.1 p.2) ''
      (Set.Icc (0:ℝ) 1 ×ˢ Metric.closedBall z₀ (r / 2)) := ⟨_, rfl⟩
  have hS : IsCompact S := hSd ▸ (isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (((continuous_Lt X).comp continuous_fst).clm_apply continuous_snd)
  have hSc : S ⊆ X.cone := by rw [hSd]; rintro _ ⟨p, hp, rfl⟩; exact Lt_mem X (hcb hp.2) hp.1
  have hbd : ∀ j : ℕ, ∃ C, 0 ≤ C ∧ ∀ y ∈ S, ‖iteratedFDeriv ℝ j A y‖ ≤ C := fun j => by
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn ((iter_cont X hA j).mono hSc)
    exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩
  obtain ⟨C1, hC1, hb1⟩ := hbd k
  obtain ⟨C2, hC2, hb2⟩ := hbd (k - 1)
  refine ⟨fun _ => C1 * (‖FstSubSnd X‖ * (‖z₀‖ + r)) + k * (C2 * ‖FstSubSnd X‖), integrable_const _, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hr)] with z hz
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' := Set.Ioc_subset_Icc_self ht
  have hzc : z ∈ Metric.closedBall z₀ (r / 2) := Metric.ball_subset_closedBall hz
  have hyS : SegmentInterpolationMap X t z ∈ S := by rw [hSd]; exact ⟨(t, z), ⟨ht', hzc⟩, rfl⟩
  refine ((ig_iteratedFDeriv_bound X hA ht').2 z (hcb hzc) k).trans ?_
  have hL := norm_Lt_le X ht'
  have hLk : ‖SegmentInterpolationMap X t‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hL
  have hLk1 : ‖SegmentInterpolationMap X t‖ ^ (k - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hL
  have hPz : ‖FstSubSnd X z + 0‖ ≤ ‖FstSubSnd X‖ * (‖z₀‖ + r) := by
    rw [add_zero]
    refine ((FstSubSnd X).le_opNorm z).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h1 := mem_closedBall_iff_norm.1 hzc
    have h2 := norm_le_insert' z z₀
    linarith
  have e1 := hb1 _ hyS
  have e2 := hb2 _ hyS
  rw [one_mul]
  have f1 : ‖iteratedFDeriv ℝ k A (SegmentInterpolationMap X t z)‖ * ‖SegmentInterpolationMap X t‖ ^ k * ‖FstSubSnd X z + 0‖ ≤ C1 * (‖FstSubSnd X‖ * (‖z₀‖ + r)) := by
    calc _ ≤ C1 * 1 * (‖FstSubSnd X‖ * (‖z₀‖ + r)) := by gcongr
      _ = _ := by ring
  have f2 : ‖iteratedFDeriv ℝ (k - 1) A (SegmentInterpolationMap X t z)‖ * ‖SegmentInterpolationMap X t‖ ^ (k - 1) * ‖FstSubSnd X‖ ≤ C2 * ‖FstSubSnd X‖ := by
    calc _ ≤ C2 * 1 * ‖FstSubSnd X‖ := by gcongr
      _ = _ := by ring
  have := mul_le_mul_of_nonneg_left f2 (Nat.cast_nonneg (α := ℝ) k)
  linarith

end gen
end ArtinGaloisProofs.z6seg
