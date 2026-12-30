import Gln.ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.Basic
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6seg
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma Lt_act (g : GL (Fin N) K) (t : ℝ) (w : X.H × X.H) : SegmentInterpolationMap X t (diagonalActionOnPair X g w) = X.act g (SegmentInterpolationMap X t w) := by
  simp only [Lt_apply, diagonalActionOnPair, ← actLin_apply, map_add, map_smul]

lemma Pm_actP (g : GL (Fin N) K) (w : X.H × X.H) : FstSubSnd X (diagonalActionOnPair X g w) = X.act g (FstSubSnd X w) := by
  simp only [fstSubSnd_apply, diagonalActionOnPair, ← actLin_apply, map_sub]

def mvL (M : Matrix X.δ X.δ ℂ) : (X.δ → ℂ) →L[ℝ] (X.δ → ℂ) :=
  LinearMap.toContinuousLinearMap ((Matrix.mulVecLin M).restrictScalars ℝ)

lemma mulVec_linearMap_apply (M : Matrix X.δ X.δ ℂ) (v : X.δ → ℂ) : mvL X M v = M *ᵥ v := rfl

theorem segmentHomotopyEquivariant_proof : ArtinGalois.ConeSegmentHomotopy.SegmentHomotopyEquivariant := by
  unfold ArtinGalois.ConeSegmentHomotopy.SegmentHomotopyEquivariant ArtinGalois.Z.ForallSetups
  intro K _ _ N X m η hη
  have hc : ∀ a, ContinuousOn (η · a) X.cone := fun a => (hη.smooth a).continuousOn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g z hz a W
    have hz' : diagonalActionOnPair X g z ∈ X.cone ×ˢ X.cone := ⟨ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hz.1, ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hz.2⟩
    have hi := homotopy_integrand_integrable X (hc a) hz
    rw [segΩ_eq, segΩ_eq, int_apply (homotopy_integrand_integrable X (hc _) hz'), int_apply hi, ← mulVec_linearMap_apply,
      ← ((mvL X (X.ρ false g)).integral_comp_comm (int_eval hi W))]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hx := Lt_mem X hz (Set.Ioc_subset_Icc_self ht)
    simp only [mulVec_linearMap_apply, ig_apply_eq_vecCons]
    have e : (Matrix.vecCons (FstSubSnd X (diagonalActionOnPair X g z)) fun i => SegmentInterpolationMap X t (diagonalActionOnPair X g (W i))) =
        fun j => X.act g (Matrix.vecCons (FstSubSnd X z) (fun i => SegmentInterpolationMap X t (W i)) j) := by
      funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [Lt_act, Pm_actP]
    rw [e, Lt_act]
    exact hη.eqv g _ hx a _
  · intro u hu z hz a
    rw [segΩ_eq, segΩ_eq]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have := hη.lev u hu _ (Lt_mem X hz (Set.Ioc_subset_Icc_self ht)) a
    simp only [ig, this]
  · intro r hr z hz a W
    have hz' : r • z ∈ X.cone ×ˢ X.cone := ⟨cone_smul X hz.1 hr, cone_smul X hz.2 hr⟩
    rw [segΩ_eq, segΩ_eq, int_apply (homotopy_integrand_integrable X (hc a) hz'), int_apply (homotopy_integrand_integrable X (hc a) hz)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [ig_apply_eq_vecCons]
    have e : (Matrix.vecCons (FstSubSnd X (r • z)) fun i => SegmentInterpolationMap X t ((r • W) i)) =
        r • Matrix.vecCons (FstSubSnd X z) (fun i => SegmentInterpolationMap X t (W i)) := by
      funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [map_smul]
    rw [e, (SegmentInterpolationMap X t).map_smul r z]
    exact hη.scale r hr _ (Lt_mem X hz (Set.Ioc_subset_Icc_self ht)) a _
  · intro z hz a W i hWi
    rw [segΩ_eq, int_apply (homotopy_integrand_integrable X (hc a) hz)]
    refine (setIntegral_congr_fun (g := fun _ => (0 : X.δ → ℂ)) measurableSet_Ioc fun t ht => ?_).trans (by simp)
    simp only [ig_apply_eq_vecCons]
    exact hη.basic _ (Lt_mem X hz (Set.Ioc_subset_Icc_self ht)) a _ i.succ (by simp [hWi])

end ArtinGaloisProofs.z6seg
