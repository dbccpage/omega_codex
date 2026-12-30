import Gln.ArtinConjecture.GaloisFields.Analysis.ShuffleTriangulation.ShuffleDeterminant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MeasureTheory

namespace ArtinGaloisProofs.z6tri

theorem mp_det {k : ℕ} (f : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (hf : |LinearMap.det f| = 1) :
    MeasurePreserving f volume volume ∧ MeasurableEmbedding f := by
  have h0 : LinearMap.det f ≠ 0 := by intro h; rw [h, abs_zero] at hf; exact zero_ne_one hf
  have hu : IsUnit f := (LinearMap.isUnit_iff_isUnit_det f).2 (Ne.isUnit h0)
  obtain ⟨g, hg⟩ := hu.exists_left_inv
  obtain ⟨g', hg'⟩ := hu.exists_right_inv
  have hinj : Function.Injective f := fun x y h => by
    have := congrArg g h
    simpa [← Module.End.mul_apply, hg] using this
  have hsurj : Function.Surjective f := fun y => ⟨g' y, by
    have := congrArg (fun h : Module.End ℝ (Fin k → ℝ) => h y) hg'
    simpa [Module.End.mul_apply] using this⟩
  let e := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  have he : (e.toContinuousLinearEquiv.toHomeomorph : (Fin k → ℝ) → (Fin k → ℝ)) = f := rfl
  refine ⟨⟨f.continuous_of_finiteDimensional.measurable, ?_⟩, he ▸ e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume h0, abs_inv, hf, inv_one,
    ENNReal.ofReal_one, one_smul]

theorem integral_det {k : ℕ} (f : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (hf : |LinearMap.det f| = 1)
    (F : (Fin k → ℝ) → ℂ) : ∫ x, F (f x) = ∫ y, F y :=
  (mp_det f hf).1.integral_comp (mp_det f hf).2 F

def splitCoordinatesMeasurableEquiv (q q' : ℕ) : (Fin (q + q') → ℝ) ≃ᵐ (Fin q → ℝ) × (Fin q' → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ)

theorem splitCoordinatesMeasurableEquiv_coe (q q' : ℕ) : (splitCoordinatesMeasurableEquiv q q' : (Fin (q + q') → ℝ) → _) = SplitCoordinatesEquiv q q' := by
  funext w; rw [JL_apply_eq_castAdd_natAdd]; ext i
  · change (Equiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv.symm w) (Sum.inl i) = _
    rw [show (Sum.inl i : Fin q ⊕ Fin q') = finSumFinEquiv.symm (Fin.castAdd q' i) by simp,
      Equiv.piCongrLeft_apply_apply]
  · change (Equiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv.symm w) (Sum.inr i) = _
    rw [show (Sum.inr i : Fin q ⊕ Fin q') = finSumFinEquiv.symm (Fin.natAdd q i) by simp,
      Equiv.piCongrLeft_apply_apply]

theorem splitCoordinatesMeasurableEquiv_measurePreserving (q q' : ℕ) : MeasurePreserving (splitCoordinatesMeasurableEquiv q q') volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finSumFinEquiv (m := q) (n := q')).symm)
      volume volume := volume_measurePreserving_piCongrLeft _ _
  have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin q ⊕ Fin q' => ℝ) volume volume :=
    measurePreserving_sumPiEquivProdPi (fun _ => volume)
  exact h2.comp h1

theorem integral_comp_splitCoordinatesEquiv (q q' : ℕ) (F : (Fin q → ℝ) × (Fin q' → ℝ) → ℂ) :
    ∫ w, F (SplitCoordinatesEquiv q q' w) = ∫ p, F p := by
  rw [← splitCoordinatesMeasurableEquiv_coe]; exact (splitCoordinatesMeasurableEquiv_measurePreserving q q').integral_comp (splitCoordinatesMeasurableEquiv q q').measurableEmbedding F

theorem measurable_Xp (q q' k : ℕ) : Measurable fun p : (Fin q → ℝ) × (Fin q' → ℝ) => ConcatenatedTailSums q q' p k := by
  unfold ConcatenatedTailSums ExtendByZeroNat₂
  split_ifs
  all_goals first
    | exact measurable_const
    | exact ((continuous_apply _).comp
      ((LinearMap.continuous_of_finiteDimensional (UpperOnesLinearMap q)).comp continuous_fst)).measurable
    | exact ((continuous_apply _).comp
      ((LinearMap.continuous_of_finiteDimensional (UpperOnesLinearMap q')).comp continuous_snd)).measurable

theorem measurableSet_decreasing_region {X : Type} [MeasurableSpace X] (n : ℕ) (F : ℕ → X → ℝ) (hF : ∀ k, Measurable (F k)) :
    MeasurableSet {p | IsAntitoneInUnitInterval n fun k => F k p} := by
  have : {p | IsAntitoneInUnitInterval n fun k => F k p} = (⋂ m, ⋂ l, {p | m ≤ l → l < n → F l p ≤ F m p}) ∩
      ⋂ m, {p | m < n → 0 ≤ F m p ∧ F m p ≤ 1} := by
    ext p; simp [IsAntitoneInUnitInterval]
  rw [this]
  refine MeasurableSet.inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun l => ?_)
    (MeasurableSet.iInter fun m => ?_)
  · by_cases h1 : m ≤ l <;> by_cases h2 : l < n <;> simp [h1, h2, measurableSet_le (hF l) (hF m)]
  · by_cases h : m < n
    · simp only [h, true_implies]
      exact (measurableSet_le measurable_const (hF m)).inter (measurableSet_le (hF m) measurable_const)
    · simp [h]

theorem gen_ae (q q' : ℕ) : ∀ᵐ p ∂(volume : Measure ((Fin q → ℝ) × (Fin q' → ℝ))), Gen q q' (ConcatenatedTailSums q q' p) := by
  rw [ae_iff]
  let ℓ : Fin q → Fin q' → ((Fin q → ℝ) × (Fin q' → ℝ)) →ₗ[ℝ] ℝ := fun i j =>
    (LinearMap.proj i ∘ₗ UpperOnesLinearMap q ∘ₗ LinearMap.fst ℝ _ _) - (LinearMap.proj j ∘ₗ UpperOnesLinearMap q' ∘ₗ LinearMap.snd ℝ _ _)
  have hsub : {p : (Fin q → ℝ) × (Fin q' → ℝ) | ¬ Gen q q' (ConcatenatedTailSums q q' p)} ⊆
      ⋃ i, ⋃ j, (LinearMap.ker (ℓ i j) : Set _) := by
    intro p hp
    simp only [Gen, Set.mem_ofPred_eq] at hp; push Not at hp
    obtain ⟨i, hi, j, hj, h⟩ := hp
    simp only [Set.mem_iUnion, SetLike.mem_coe, LinearMap.mem_ker]
    refine ⟨⟨i, hi⟩, ⟨j, hj⟩, ?_⟩
    have e1 : ConcatenatedTailSums q q' p i = UpperOnesLinearMap q p.1 ⟨i, hi⟩ := by simp [ConcatenatedTailSums, ExtendByZeroNat₂, hi]
    have e2 : ConcatenatedTailSums q q' p (q + j) = UpperOnesLinearMap q' p.2 ⟨j, hj⟩ := by simp [ConcatenatedTailSums, ExtendByZeroNat₂, hj]
    simp only [ℓ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.fst_apply, LinearMap.snd_apply]
    rw [← e1, ← e2, h, sub_self]
  refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j => ?_)
  haveI : (volume : Measure ((Fin q → ℝ) × (Fin q' → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  apply Measure.addHaar_submodule
  intro htop
  have hmem : ((Pi.single i (1:ℝ) : Fin q → ℝ), (0 : Fin q' → ℝ)) ∈ LinearMap.ker (ℓ i j) := by
    rw [htop]; trivial
  rw [LinearMap.mem_ker] at hmem
  simp only [ℓ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, map_zero, Pi.zero_apply, sub_zero, upperOnesLinearMap_apply] at hmem
  rw [Finset.sum_eq_single i] at hmem
  · simp at hmem
  · intro l _ hl; simp [Pi.single_apply, hl]
  · simp

end ArtinGaloisProofs.z6tri
end
