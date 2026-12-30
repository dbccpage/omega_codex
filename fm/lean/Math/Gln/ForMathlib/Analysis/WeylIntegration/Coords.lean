import Gln.ForMathlib.Analysis.WeylIntegration.Proof.Defs

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Real Nat ComplexConjugate
open Science.CliqueDecomposition (LabelPair)

noncomputable section

namespace Science.WeylIntegration

variable {n : ℕ}

theorem measurableEmbedding_hermOfCoords : MeasurableEmbedding (hermOfCoords (n := n)) :=
  (hermHomeo (n := n)).measurableEmbedding

theorem measurePreserving_hermOfCoords :
    MeasurePreserving (hermOfCoords (n := n)) volume (hermVolume n) :=
  ⟨measurableEmbedding_hermOfCoords.measurable, rfl⟩

instance : SigmaFinite (hermVolume n) :=
  (hermHomeo (n := n)).toMeasurableEquiv.sigmaFinite_map

theorem hermOfCoords_diag (x : Fin n → ℝ) : hermOfCoords (x, 0) = hermDiag x := by
  apply Subtype.ext
  ext i j
  rw [hermOfCoords_apply]
  change _ = diagonal (fun i => (x i : ℂ)) i j
  split_ifs with h h'
  · simp [diagonal_apply_ne _ h.ne]
  · simp [diagonal_apply_ne _ h'.ne']
  · obtain rfl : i = j := le_antisymm (not_lt.1 h') (not_lt.1 h)
    simp

theorem prod_upper {ι M : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderTop ι] [CommMonoid M]
    (f : ι → ι → M) : ∏ p : {p : ι × ι // p.1 < p.2}, f p.1.1 p.1.2 = ∏ i, ∏ j ∈ Finset.Ioi i, f i j := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun p : ι × ι => p.1 < p.2)
    (by simp) (fun p : ι × ι => f p.1 p.2), Finset.prod_filter,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  congr 1
  ext j; simp

theorem card_upper (n : ℕ) : Fintype.card (LabelPair n) = n * (n - 1) / 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]

private theorem prod_prod_eq_upper {ι M : Type*} [Fintype ι] [LinearOrder ι] [CommMonoid M] (f : ι → ι → M) :
    ∏ i, ∏ j, f i j = (∏ i, f i i) * ∏ p : {p : ι × ι // p.1 < p.2}, (f p.1.1 p.1.2 * f p.1.2 p.1.1) := by
  let := LocallyFiniteOrderTop.ofIci ι (fun a => {x | a ≤ x}) (by simp)
  let := LocallyFiniteOrderBot.ofIic ι (fun a => {x | x ≤ a}) (by simp)
  rw [prod_upper (fun i j => f i j * f j i), Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Fintype.prod_eq_mul_prod_compl i _

theorem sum_sum_eq_upper {ι M : Type*} [Fintype ι] [LinearOrder ι] [AddCommMonoid M] (f : ι → ι → M) :
    ∑ i, ∑ j, f i j = (∑ i, f i i) + ∑ p : {p : ι × ι // p.1 < p.2}, (f p.1.1 p.1.2 + f p.1.2 p.1.1) :=
  prod_prod_eq_upper (M := Multiplicative M) f

theorem det_mulUpper (m : LabelPair n → ℂ) : (ContinuousLinearMap.mul ℝ (LabelPair n → ℂ) m).det = ∏ p, ‖m p‖ ^ 2 := by
  have h : ((ContinuousLinearMap.mul ℝ (LabelPair n → ℂ) m : (LabelPair n → ℂ) →L[ℝ] (LabelPair n → ℂ)) : (LabelPair n → ℂ) →ₗ[ℝ] (LabelPair n → ℂ)) =
      LinearMap.pi fun p => (Algebra.lmul ℝ ℂ (m p)).comp (LinearMap.proj p) := by
    rfl
  rw [ContinuousLinearMap.det, h, LinearMap.det_pi]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

theorem adCoords_apply (A : Mat n) (x : Coords n) :
    adCoords A x = ofMat (A * toMat x * star A) := rfl

theorem toMat_adCoords (A : Mat n) (x : Coords n) :
    toMat (adCoords A x) = A * toMat x * star A :=
  toMat_ofMat ((hermOfCoords x).2.conjugate A)

private theorem adCoords_mul (A B : Mat n) : adCoords (A * B) = (adCoords A).comp (adCoords B) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.comp_apply, adCoords_apply A, toMat_adCoords, adCoords_apply, star_mul]
  simp only [Matrix.mul_assoc]

private theorem adCoords_one : adCoords (1 : Mat n) = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [adCoords_apply, star_one, one_mul, mul_one, ofMat_toMat, ContinuousLinearMap.id_apply]

private theorem det_adCoords_mul (A B : Mat n) :
    (adCoords (A * B)).det = (adCoords A).det * (adCoords B).det := by
  rw [adCoords_mul]
  exact LinearMap.det_comp _ _

private theorem det_adCoords_diagonal (d : Fin n → ℂ) :
    (adCoords (diagonal d)).det = ‖(diagonal d).det‖ ^ (2 * n) := by
  have h : ((adCoords (diagonal d) : Coords n →L[ℝ] Coords n) : Coords n →ₗ[ℝ] Coords n) =
      LinearMap.prodMap
        (LinearMap.pi fun i => (Algebra.lmul ℝ ℝ (‖d i‖ ^ 2)).comp (LinearMap.proj i))
        (ContinuousLinearMap.mul ℝ (LabelPair n → ℂ) fun p => d p.1.1 * conj (d p.1.2) :) := by
    refine LinearMap.ext fun x => ?_
    change ofMat (diagonal d * toMat x * star (diagonal d)) = (fun i => ‖d i‖ ^ 2 * x.1 i,
      fun p => d p.1.1 * conj (d p.1.2) * x.2 p)
    rw [ofMat_apply, star_eq_conjTranspose, diagonal_conjTranspose]
    ext i
    · simp only [mul_diagonal, diagonal_mul, toMat_apply, hermOfCoords_apply_self, Pi.star_apply,
        RCLike.star_def]
      rw [mul_right_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    · simp only [mul_diagonal, diagonal_mul, toMat_apply, hermOfCoords_apply_upper, Pi.star_apply,
        RCLike.star_def]
      ring
  rw [ContinuousLinearMap.det, h, LinearMap.det_prodMap, LinearMap.det_pi,
    ← ContinuousLinearMap.det, det_mulUpper]
  have h1 : ∀ i, LinearMap.det (Algebra.lmul ℝ ℝ (‖d i‖ ^ 2)) = ‖d i‖ ^ 2 := by
    intro i
    rw [← Algebra.norm_apply]; simp
  have h2 := prod_prod_eq_upper (fun (i : Fin n) _ => ‖d i‖ ^ 2)
  simp only [h1, norm_mul, RCLike.norm_conj, mul_pow]
  rw [← h2, det_diagonal, norm_prod, pow_mul, ← Finset.prod_pow, ← Finset.prod_pow]
  simp

private theorem det_adCoords_transvection {i j : Fin n} (h : i ≠ j) (c : ℂ) :
    (adCoords (transvection i j c)).det = 1 := by
  set D : Mat n := diagonal (Function.update 1 i 2) with hD
  have h1 : D * transvection i j c = transvection i j (c + c) * D := by
    ext a b
    simp only [hD, diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, one_apply,
      single_apply, Function.update_apply, Pi.one_apply]
    by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases hab : a = b <;>
      by_cases hbi : b = i <;> simp_all [eq_comm]; ring
  have hD0 : (adCoords D).det ≠ 0 := by
    rw [hD, det_adCoords_diagonal, det_diagonal]
    refine pow_ne_zero _ (norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.2 fun a _ => ?_))
    rw [Function.update_apply]; split_ifs <;> simp
  have h2 := congrArg (fun A => (adCoords A).det) h1
  simp only [← transvection_mul_transvection_same i j h, det_adCoords_mul] at h2
  have h3 : (adCoords (transvection i j c)).det * (adCoords (transvection i j (-c))).det = 1 := by
    rw [← det_adCoords_mul, transvection_mul_transvection_same i j h, add_neg_cancel,
      transvection_zero, adCoords_one]
    exact LinearMap.det_id
  have h4 := left_ne_zero_of_mul_eq_one h3
  rw [mul_comm] at h2
  have h5 := mul_right_cancel₀ hD0 h2
  exact (mul_eq_left₀ h4).1 h5.symm

theorem det_adCoords (A : Mat n) : (adCoords A).det = ‖A.det‖ ^ (2 * n) := by
  refine diagonal_transvection_induction (fun A => (adCoords A).det = ‖A.det‖ ^ (2 * n)) A
    (fun D _ => det_adCoords_diagonal D) (fun t => ?_) (fun A B hA hB => ?_)
  · rw [TransvectionStruct.det, norm_one, one_pow]
    exact det_adCoords_transvection t.hij t.c
  · rw [det_adCoords_mul, hA, hB, det_mul, norm_mul, mul_pow]

theorem norm_det_unitary (U : unitaryGroup (Fin n) ℂ) : ‖(U : Mat n).det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (det_of_mem_unitary U.2)

theorem det_adCoords_unitary (U : unitaryGroup (Fin n) ℂ) : (adCoords (U : Mat n)).det = 1 := by
  rw [det_adCoords, norm_det_unitary, one_pow]

theorem coe_hermConj (U : unitaryGroup (Fin n) ℂ) (H : Herm n) :
    (hermConj U H : Mat n) = (U : Mat n) * H * star (U : Mat n) := rfl

theorem coe_hermDiag (x : Fin n → ℝ) : (hermDiag x : Mat n) = diagonal fun i => (x i : ℂ) := rfl

theorem hermConj_mul (U V : unitaryGroup (Fin n) ℂ) (H : Herm n) :
    hermConj (U * V) H = hermConj U (hermConj V H) := by
  apply Subtype.ext
  simp only [coe_hermConj, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

theorem hermConj_one (H : Herm n) : hermConj 1 H = H := by
  apply Subtype.ext
  simp [coe_hermConj]

theorem continuous_hermConj :
    Continuous fun p : unitaryGroup (Fin n) ℂ × Herm n => hermConj p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem continuous_hermDiag : Continuous (hermDiag (n := n)) := by
  refine Continuous.subtype_mk (Continuous.matrix_diagonal ?_) _
  fun_prop

private theorem hermConj_hermOfCoords (U : unitaryGroup (Fin n) ℂ) (x : Coords n) :
    hermConj U (hermOfCoords x) = hermOfCoords (adCoords (U : Mat n) x) :=
  Subtype.ext (toMat_adCoords (U : Mat n) x).symm

scoped instance isAddHaarMeasure_volume_coords : (volume : Measure (Coords n)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

theorem measurePreserving_hermConj (U : unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (hermConj U) (hermVolume n) (hermVolume n) := by
  have hc : Measurable (hermConj U) :=
    (continuous_hermConj.comp (Continuous.prodMk_right U)).measurable
  have hm := measurableEmbedding_hermOfCoords (n := n) |>.measurable
  refine ⟨hc, ?_⟩
  have h1 : Measure.map (adCoords (U : Mat n)) volume = volume := by
    have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Coords n))
      (f := (adCoords (U : Mat n) : Coords n →ₗ[ℝ] Coords n))
      (by rw [← ContinuousLinearMap.det, det_adCoords_unitary]; exact one_ne_zero)
    rw [← ContinuousLinearMap.det, det_adCoords_unitary] at this
    simpa using this
  have h2 : hermConj U ∘ hermOfCoords = hermOfCoords ∘ adCoords (U : Mat n) :=
    funext (hermConj_hermOfCoords U)
  rw [hermVolume, Measure.map_map hc hm, h2,
    ← Measure.map_map hm (adCoords (U : Mat n)).continuous.measurable, h1]

private def hermAddEquiv : Coords n ≃ₜ+ Herm n where
  toEquiv := (hermHomeo (n := n)).toEquiv
  map_add' x y := Subtype.ext (toMat.map_add x y)
  continuous_toFun := (hermHomeo (n := n)).continuous
  continuous_invFun := (hermHomeo (n := n)).symm.continuous

theorem isAddHaarMeasure_hermVolume (n : ℕ) : (hermVolume n).IsAddHaarMeasure :=
  (hermAddEquiv (n := n)).isAddHaarMeasure_map volume

end Science.WeylIntegration
