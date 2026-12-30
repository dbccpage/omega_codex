import Gln.ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.LocalDomination
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6seg
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
section gen
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

lemma hasDerivAt_Lt (w : X.H × X.H) (t : ℝ) : HasDerivAt (fun t => SegmentInterpolationMap X t w) (FstSubSnd X w) t := by
  have h : HasDerivAt (fun t : ℝ => t • w.1 + (1 - t) • w.2) ((1:ℝ) • w.1 + (-1:ℝ) • w.2) t :=
    ((hasDerivAt_id t).smul_const w.1).add (((hasDerivAt_id t).const_sub 1).smul_const w.2)
  convert h using 1
  · funext s; simp [SegmentInterpolationMap]
  · simp [fstSubSnd_apply, sub_eq_add_neg]

lemma removeNth_succ_cons {n : ℕ} {α : Type} (u : α) (V : Fin (n + 1) → α) (i : Fin (n + 1)) :
    Fin.removeNth i.succ (Matrix.vecCons u V) = Matrix.vecCons u (Fin.removeNth i V) := by
  funext j; refine Fin.cases ?_ (fun k => ?_) j
  · simp [Fin.removeNth]
  · simp [Fin.removeNth, Fin.succ_succAbove_succ]

lemma closed_id {A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F} {y : X.H} (hcl : extDeriv A y = 0) (u : X.H)
    (V : Fin (m + 1) → X.H) :
    fderiv ℝ A y u V = ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ A y (V i) (Matrix.vecCons u (Fin.removeNth i V)) := by
  have h := congrArg (fun φ => φ (Matrix.vecCons u V)) hcl
  simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero, Matrix.cons_val_zero, Fin.tail_def,
    Matrix.cons_val_succ, removeNth_succ_cons, Fin.val_succ] at h
  have e : ∑ i : Fin (m + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) • fderiv ℝ A y (V i) (Matrix.vecCons u (Fin.removeNth i V)) =
      -∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ A y (V i) (Matrix.vecCons u (Fin.removeNth i V)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ, mul_neg_one, neg_smul]
  rw [e, add_neg_eq_zero] at h
  exact h

lemma alternating_update_eq_vecCons_removeNth (α : X.H [⋀^Fin (m + 1)]→L[ℝ] F) (V : Fin (m + 1) → X.H) (i : Fin (m + 1)) (x : X.H) :
    α (Function.update V i x) = (-1 : ℤ) ^ (i : ℕ) • α (Matrix.vecCons x (Fin.removeNth i V)) := by
  rw [← Fin.insertNth_removeNth, ContinuousAlternatingMap.map_insertNth]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma ext_pt {A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F} (hA : ContDiffOn ℝ ∞ A X.cone)
    (hcl : ∀ x ∈ X.cone, extDeriv A x = 0) {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (W : Fin (m + 1) → X.H × X.H) :
    HasDerivAt (fun s => A (SegmentInterpolationMap X s z) (fun i => SegmentInterpolationMap X s (W i))) (extDeriv (fun z => ig X A t z) z W) t := by
  have hy := Lt_mem X hz ht
  have hAd : HasFDerivAt A (fderiv ℝ A (SegmentInterpolationMap X t z)) (SegmentInterpolationMap X t z) :=
    ((hA.contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hR : HasDerivAt (fun s => A (SegmentInterpolationMap X s z) (fun i => SegmentInterpolationMap X s (W i)))
      (fderiv ℝ A (SegmentInterpolationMap X t z) (FstSubSnd X z) (fun i => SegmentInterpolationMap X t (W i)) +
        ∑ i, A (SegmentInterpolationMap X t z) (Function.update (fun i => SegmentInterpolationMap X t (W i)) i (FstSubSnd X (W i)))) t := by
    have := (hAd.comp t (hasDerivAt_Lt X z t).hasFDerivAt).continuousAlternatingMap_apply
      (fun i => (hasDerivAt_Lt X (W i) t).hasFDerivAt)
    convert this.hasDerivAt using 1
    all_goals simp [ContinuousAlternatingMap.toContinuousLinearMap_apply, ContinuousLinearMap.toSpanSingleton_apply]
  refine hR.congr_deriv ?_
  have hcd : ContDiff ℝ ∞ (cur (H := X.H) (F := F) (m := m)) := by exact ContinuousLinearMap.contDiff _
  have hAL : HasFDerivAt (fun z => A (SegmentInterpolationMap X t z)) ((fderiv ℝ A (SegmentInterpolationMap X t z)).comp (SegmentInterpolationMap X t)) z :=
    hAd.comp z (SegmentInterpolationMap X t).hasFDerivAt
  have hcur := (hcd.differentiable (by simp) (A (SegmentInterpolationMap X t z))).hasFDerivAt.comp z hAL
  have happ := hcur.clm_apply (FstSubSnd X).hasFDerivAt
  have hfull := (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin m) (F := F) (SegmentInterpolationMap X t)).hasFDerivAt.comp z happ
  have hig : HasFDerivAt (fun z => ig X A t z) _ z := hfull
  have hD : ∀ w v, fderiv ℝ (fun z => ig X A t z) z w v =
      A (SegmentInterpolationMap X t z) (Matrix.vecCons (FstSubSnd X w) fun j => SegmentInterpolationMap X t (v j)) +
        fderiv ℝ A (SegmentInterpolationMap X t z) (SegmentInterpolationMap X t w) (Matrix.vecCons (FstSubSnd X z) fun j => SegmentInterpolationMap X t (v j)) := by
    intro w v
    rw [hig.fderiv]
    simp [cur_eq_curryLeft]
    rfl
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [hD, smul_add, Finset.sum_add_distrib]
  rw [closed_id X (hcl _ hy) (FstSubSnd X z) (fun i => SegmentInterpolationMap X t (W i)), add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => alternating_update_eq_vecCons_removeNth X _ _ i _

theorem seg_homotopy (hD : ArtinGalois.Z.DominatedParametricIntegralSmooth) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F} (hA : ContDiffOn ℝ ∞ A X.cone)
    (hcl : ∀ x ∈ X.cone, extDeriv A x = 0) :
    ContDiffOn ℝ ∞ (fun z => ∫ t in Set.Ioc (0:ℝ) 1, ig X A t z) (X.cone ×ˢ X.cone) ∧
    ∀ z ∈ X.cone ×ˢ X.cone, ∀ W : Fin (m + 1) → X.H × X.H,
      extDeriv (fun z => ∫ t in Set.Ioc (0:ℝ) 1, ig X A t z) z W =
        A z.1 (fun i => (W i).1) - A z.2 (fun i => (W i).2) := by
  have hO : IsOpen (X.cone ×ˢ X.cone) := (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)
  have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0:ℝ) 1)),
      ContDiffOn ℝ ∞ (fun z => ig X A t z) (X.cone ×ˢ X.cone) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (ig_iteratedFDeriv_bound X hA (Set.Ioc_subset_Icc_self ht)).1
  have h2 : ∀ z ∈ X.cone ×ˢ X.cone, AEStronglyMeasurable (fun t => ig X A t z) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    fun z hz => (homotopy_integrand_integrable X hA.continuousOn hz).aestronglyMeasurable
  haveI : CompleteSpace ((X.H × X.H) [⋀^Fin m]→L[ℝ] F) := by exact ContinuousAlternatingMap.instCompleteSpace
  haveI : CompleteSpace ((X.H × X.H) [⋀^Fin (m + 1)]→L[ℝ] F) := by exact ContinuousAlternatingMap.instCompleteSpace
  obtain ⟨hsm, hder⟩ := hD (X.H × X.H) (X.cone ×ˢ X.cone) hO ((X.H × X.H) [⋀^Fin m]→L[ℝ] F) ℝ
    (volume.restrict (Set.Ioc (0:ℝ) 1)) (fun z t => ig X A t z) h1 h2 (dom_full X hA)
  refine ⟨hsm, fun z hz W => ?_⟩
  obtain ⟨hG, hfd⟩ := hder z hz
  have hE : extDeriv (fun z => ∫ t in Set.Ioc (0:ℝ) 1, ig X A t z) z =
      ∫ t in Set.Ioc (0:ℝ) 1, extDeriv (fun z => ig X A t z) z := by
    rw [extDeriv, hfd]
    exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (X.H × X.H) F).integral_comp_comm hG).symm
  have hEi : Integrable (fun t => extDeriv (fun z => ig X A t z) z) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (X.H × X.H) F).integrable_comp hG
  rw [hE, int_apply hEi]
  have hint : IntervalIntegrable (fun t => extDeriv (fun z => ig X A t z) z W) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (int_eval hEi W)
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => A (SegmentInterpolationMap X s z) (fun i => SegmentInterpolationMap X s (W i)))
      (fun t ht => ext_pt X hA hcl hz (by rwa [Set.uIcc_of_le zero_le_one] at ht) W) hint]
  simp [Lt_apply]

end gen
end ArtinGaloisProofs.z6seg
