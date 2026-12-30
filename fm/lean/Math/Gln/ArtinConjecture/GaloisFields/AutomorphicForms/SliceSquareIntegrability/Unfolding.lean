import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.WeightTranslation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem continuous_cIh (w : InfinitePlace k) : Continuous (infinitePlaceComponentHom w) := by
  have h1 : Continuous fun a : RamanujanSelberg.Ad k => a.1 w := (continuous_apply w).comp continuous_fst
  have h2 : Continuous (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)) := by
    have : (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) : w.Completion → ℂ) =
        InfinitePlace.Completion.extensionEmbedding w := funext fun x => rfl
    rw [this]; exact (InfinitePlace.Completion.isometry_extensionEmbedding (v := w)).continuous
  exact h2.comp h1

theorem continuous_complexComponent_apply (w : InfinitePlace k) : Continuous fun y : RamanujanSelberg.G k r => cI w y := by
  have : (fun y : RamanujanSelberg.G k r => cI w y) = fun y => (y.val).map (infinitePlaceComponentHom w) := funext fun y => rfl
  rw [this]
  exact Units.continuous_val.matrix_map (continuous_cIh w)

theorem continuous_complexComponent_inv (w : InfinitePlace k) : Continuous fun y : RamanujanSelberg.G k r => cI w y⁻¹ := by
  have : (fun y : RamanujanSelberg.G k r => cI w y⁻¹) = fun y => ((y⁻¹ : RamanujanSelberg.G k r).val).map (infinitePlaceComponentHom w) := funext fun y => rfl
  rw [this]
  exact Units.continuous_coe_inv.matrix_map (continuous_cIh w)

theorem continuous_mnorm {N : ℕ} : Continuous fun A : Matrix (Fin N) (Fin N) ℂ => ArtinGalois.KA.entrywiseNorm A := by
  unfold ArtinGalois.KA.entrywiseNorm
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_norm.comp ((continuous_apply j).comp (continuous_apply i))

theorem continuous_sliceArchWeight (hr : 1 ≤ r) (K : ℝ) : Continuous fun y : RamanujanSelberg.G k r => SliceArchWeight K y := by
  have : (fun y : RamanujanSelberg.G k r => SliceArchWeight K y) = fun y => ∏ w : InfinitePlace k, bs w y ^ (-K) := funext fun y => rfl
  rw [this]
  refine continuous_finsetProd _ fun w _ => ?_
  have hb : Continuous fun y : RamanujanSelberg.G k r => bs w y :=
    (continuous_mnorm.comp (continuous_complexComponent_apply w)).add (continuous_mnorm.comp (continuous_complexComponent_inv w))
  exact hb.rpow_const fun y => Or.inl (archimedeanSize_pos hr w y).ne'

omit [IsCMField k] in
theorem isClosed_sliceBoundedDenominatorSet (R : ℕ) : IsClosed (SliceBoundedDenominatorSet (k := k) (r := r) R) := by
  have hc : ∀ w : RamanujanSelberg.Pl k, IsClosed {z : w.adicCompletion k | Valued.v z ≤ 1} := fun w =>
    AddSubgroup.isClosed_of_isOpen (w.adicCompletionIntegers k).toSubring.toAddSubgroup
      (Valued.isOpen_valuationSubring _)
  have hev : ∀ w : RamanujanSelberg.Pl k, Continuous fun a : RamanujanSelberg.Ad k => a.2 w := fun w =>
    (RestrictedProduct.continuous_eval w).comp continuous_snd
  have hset : SliceBoundedDenominatorSet (k := k) (r := r) R = ⋂ w : RamanujanSelberg.Pl k, ⋂ i : Fin r, ⋂ j : Fin r,
      ((fun y : RamanujanSelberg.G k r => (R : w.adicCompletion k) * (cpt w y).val i j) ⁻¹' {z | Valued.v z ≤ 1} ∩
       (fun y : RamanujanSelberg.G k r => (R : w.adicCompletion k) * (cpt w y⁻¹).val i j) ⁻¹' {z | Valued.v z ≤ 1}) := by
    ext y; simp [SliceBoundedDenominatorSet]
  rw [hset]
  refine isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
  · refine (hc w).preimage (continuous_const.mul ?_)
    exact (hev w).comp (Continuous.matrix_elem Units.continuous_val i j)
  · refine (hc w).preimage (continuous_const.mul ?_)
    exact (hev w).comp (Continuous.matrix_elem Units.continuous_coe_inv i j)

omit [IsCMField k] in
theorem opens_meas : OpensMeasurableSpace (RamanujanSelberg.G k r) := ⟨le_of_eq rfl⟩

omit [IsCMField k] in
theorem countable_rationalPoints₂ : Countable (RationalGeneralLinear k r) := by
  have : Countable k := Function.Injective.countable (Module.finBasis ℚ k).equivFun.injective
  have : Countable (GL (Fin r) k) := Function.Injective.countable
    (f := fun u : GL (Fin r) k => fun i j => u.val i j) fun a b h => Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
  have hs : (RationalGeneralLinear k r : Set (RamanujanSelberg.G k r)).Countable := by
    rw [RationalGeneralLinear, MonoidHom.coe_range]; exact Set.countable_range _
  exact hs.to_subtype

theorem measurable_sliceArchWeight_mul_indicator (hr : 1 ≤ r) (K : ℝ) (R : ℕ) :
    Measurable fun y : RamanujanSelberg.G k r => ENNReal.ofReal (SliceArchWeight K y * (if y ∈ SliceBoundedDenominatorSet R then 1 else 0)) := by
  haveI := opens_meas (k := k) (r := r)
  refine ENNReal.measurable_ofReal.comp ((continuous_sliceArchWeight hr K).measurable.mul ?_)
  exact Measurable.ite (isClosed_sliceBoundedDenominatorSet R).measurableSet measurable_const measurable_const

theorem unfold_le (Z : Fix k r) (F : RamanujanSelberg.G k r → ENNReal) (hF : Measurable F) (S : ENNReal)
    (hS : ∀ x, ∑' a : RationalGeneralLinear k r, F (a.1 * x) ≤ S) :
    ∫⁻ x in Z.D, (∑' a : RationalGeneralLinear k r, F (a.1 * x)) ^ 2 ∂Z.μ ≤ (∫⁻ y, F y ∂Z.μ) * S := by
  haveI := opens_meas (k := k) (r := r)
  haveI := countable_rationalPoints₂ (k := k) (r := r)
  haveI : Z.μ.IsMulLeftInvariant := Z.h.toIsMulLeftInvariant
  haveI : MeasurableConstSMul (RationalGeneralLinear k r) (RamanujanSelberg.G k r) := ⟨fun c => (continuous_const_mul c.1).measurable⟩
  haveI : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ :=
    ⟨fun c s hs => measure_preimage_mul Z.μ c.1 s⟩
  set Θ : RamanujanSelberg.G k r → ENNReal := fun x => ∑' a : RationalGeneralLinear k r, F (a.1 * x) with hΘ
  have hinv : ∀ (b : RationalGeneralLinear k r) x, Θ (b.1 * x) = Θ x := by
    intro b x
    have := (Equiv.mulRight b).tsum_eq (fun a : RationalGeneralLinear k r => F (a.1 * x))
    rw [hΘ]; dsimp only
    rw [← this]
    exact tsum_congr fun a => by simp [mul_assoc]
  have hm : ∀ a : RationalGeneralLinear k r, Measurable fun x => F (a.1 * x) := fun a => hF.comp (continuous_const_mul _).measurable
  have hΘm : Measurable Θ := Measurable.ennreal_tsum hm
  calc ∫⁻ x in Z.D, Θ x ^ 2 ∂Z.μ = ∫⁻ x in Z.D, ∑' a : RationalGeneralLinear k r, F (a.1 * x) * Θ x ∂Z.μ := by
        refine lintegral_congr fun x => ?_
        rw [pow_two, ENNReal.tsum_mul_right]
    _ = ∑' a : RationalGeneralLinear k r, ∫⁻ x in Z.D, F (a.1 * x) * Θ x ∂Z.μ :=
        lintegral_tsum fun a => ((hm a).mul hΘm).aemeasurable
    _ = ∑' a : RationalGeneralLinear k r, ∫⁻ x in Z.D, (fun y => F y * Θ y) (a • x) ∂Z.μ := by
        refine tsum_congr fun a => lintegral_congr fun x => ?_
        show F (a.1 * x) * Θ x = F (a.1 * x) * Θ (a.1 * x)
        rw [hinv]
    _ = ∫⁻ y, F y * Θ y ∂Z.μ := (Z.fd.lintegral_eq_tsum'' (fun y => F y * Θ y)).symm
    _ ≤ ∫⁻ y, F y * S ∂Z.μ := lintegral_mono fun y => by gcongr; exact hS y
    _ = (∫⁻ y, F y ∂Z.μ) * S := lintegral_mul_const S hF
end ArtinGaloisProofs.SliceL2Bound
