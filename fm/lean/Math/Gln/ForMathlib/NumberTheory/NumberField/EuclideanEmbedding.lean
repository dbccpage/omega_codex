import Mathlib

noncomputable section
namespace AlgebraicNumberTheory
open NumberField NumberField.InfinitePlace Complex NumberField.mixedEmbedding
open NumberField.mixedEmbedding.euclidean MeasureTheory Module
open scoped Classical ComplexConjugate nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem trace_eq_sum_mixedEmbedding (x : K) : ((Algebra.trace ℚ K x : ℚ) : ℝ) =
    ∑ w : {w : InfinitePlace K // IsReal w}, (mixedEmbedding K x).1 w +
      ∑ w : {w : InfinitePlace K // IsComplex w}, 2 * ((mixedEmbedding K x).2 w).re := by
  have h1 : ((Algebra.trace ℚ K x : ℚ) : ℂ) = ∑ ρ : K →+* ℂ, ρ x := by
    have := trace_eq_sum_embeddings ℂ (K := ℚ) (L := K) (x := x)
    rw [eq_ratCast] at this
    rw [this]
    exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun ρ => rfl).symm
  have h2 : ((Algebra.trace ℚ K x : ℚ) : ℝ) = ∑ w : InfinitePlace K, w.mult * (w.embedding x).re := by
    rw [← ratCast_re, h1, re_sum, ← Finset.sum_fiberwise Finset.univ (fun ρ : K →+* ℂ => InfinitePlace.mk ρ)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← card_filter_mk_eq, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [Finset.mem_filter, ← mk_embedding w, InfinitePlace.mk_eq_iff] at hρ
    rcases hρ.2 with h | h
    · rw [h]
    · rw [← h, ComplexEmbedding.conjugate_coe_eq, conj_re]
  rw [h2, sum_eq_sum_add_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · rw [w.2.mult_eq_one, mixedEmbedding.mixedEmbedding_apply_isReal, ← embedding_of_isReal_apply w.2,
      ofReal_re, Nat.cast_one, one_mul]
  · rw [w.2.mult_eq_two, mixedEmbedding.mixedEmbedding_apply_isComplex]; simp

def euclideanEmbedding (K : Type) [Field K] [NumberField K] : K →+ euclidean.mixedSpace K where
  toFun x := (toMixed K).symm (mixedEmbedding K x)
  map_zero' := by simp
  map_add' x y := by simp

def dualEuclideanEmbedding (K : Type) [Field K] [NumberField K] : K →+ euclidean.mixedSpace K where
  toFun y := (toMixed K).symm ((mixedEmbedding K y).1, fun w => 2 * conj ((mixedEmbedding K y).2 w))
  map_zero' := by
    rw [map_zero, ← map_zero (toMixed K).symm]; congr 1; ext <;> simp
  map_add' x y := by
    rw [map_add, ← map_add (toMixed K).symm]; congr 1; ext <;> simp [mul_add]

theorem toMixed_euclideanEmbedding (x : K) : toMixed K (euclideanEmbedding K x) = mixedEmbedding K x :=
  (toMixed K).apply_symm_apply _

theorem norm_sq_euclideanMixedSpace (v : euclidean.mixedSpace K) : ‖v‖ ^ 2 =
    ∑ w, ‖(((toMixed K v).1 w : ℝ) : ℂ)‖ ^ 2 + ∑ w, ‖(toMixed K v).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Complex.norm_real]
  rfl

theorem inner_dualEuclideanEmbedding (v : euclidean.mixedSpace K) (y : K) : inner ℝ v (dualEuclideanEmbedding K y) =
    ∑ w, (toMixed K v).1 w * (mixedEmbedding K y).1 w +
      ∑ w, 2 * ((toMixed K v).2 w * (mixedEmbedding K y).2 w).re := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · change inner ℝ ((toMixed K v).1 w) ((mixedEmbedding K y).1 w) = _
    simp [mul_comm]
  · change inner ℝ ((toMixed K v).2 w) (2 * conj ((mixedEmbedding K y).2 w)) = _
    rw [Complex.inner]
    simp
    ring

theorem inner_euclideanEmbedding_dual (x y : K) : inner ℝ (euclideanEmbedding K x) (dualEuclideanEmbedding K y) = ((Algebra.trace ℚ K (x * y) : ℚ) : ℝ) := by
  rw [inner_dualEuclideanEmbedding, trace_eq_sum_mixedEmbedding, toMixed_euclideanEmbedding, map_mul]
  rfl

theorem exists_equiv_int_coords {ι : Type} [Fintype ι] (β : Basis ι ℚ K) (J : FractionalIdeal (𝓞 K)⁰ K)
    (h : ∀ x, x ∈ J ↔ x ∈ Submodule.span ℤ (Set.range β)) :
    ∃ e : (ι → ℤ) ≃ {x : K // x ∈ J}, ∀ n, (e n : K) = ∑ i, n i • β i := by
  refine ⟨(β.restrictScalars ℤ).equivFun.symm.toEquiv.trans
    (Equiv.subtypeEquivRight fun x => (h x).symm), fun n => ?_⟩
  simp [Basis.equivFun_symm_apply]

def euclideanIdealBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Basis (Free.ChooseBasisIndex ℤ I) ℝ (euclidean.mixedSpace K) :=
  (fractionalIdealLatticeBasis K I).map (toMixed K).symm.toLinearEquiv

theorem euclideanIdealBasis_apply (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (i) : euclideanIdealBasis I i = euclideanEmbedding K (basisOfFractionalIdeal K I i) := by
  rw [euclideanIdealBasis, Basis.map_apply, fractionalIdealLatticeBasis_apply]; rfl

omit [NumberField K] in
theorem map_sum_zsmul_eq_sum_cast_smul {V ι : Type} [AddCommGroup V] [Module ℝ V] [Fintype ι] (g : K →+ V) (n : ι → ℤ) (β : ι → K) :
    g (∑ i, n i • β i) = ∑ i, (n i : ℝ) • g (β i) := by
  simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]

theorem volume_fundamentalDomain_euclideanIdealBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : (volume (ZSpan.fundamentalDomain (euclideanIdealBasis I))).toReal =
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) * 2⁻¹ ^ nrComplexPlaces K * √|(discr K : ℝ)| := by
  have h1 := covolume_idealLattice K I
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K I)] at h1
  rw [← h1, euclideanIdealBasis, ← ZSpan.map_fundamentalDomain, Measure.real,
    ← (volumePreserving_toMixed K).measure_preimage
      (ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet]
  congr 2
  exact (toMixed K).toEquiv.image_symm_eq_preimage _

theorem mem_dual_iff_mem_span_traceDual (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : K) :
    x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) ↔
      x ∈ Submodule.span ℤ (Set.range (basisOfFractionalIdeal K I).traceDual) := by
  rw [← Submodule.traceDual_span_of_basis ℤ ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
    (basisOfFractionalIdeal K I) (by ext y; rw [mem_span_basisOfFractionalIdeal]; rfl),
    ← FractionalIdeal.coe_dual ℤ ℚ I.ne_zero]
  rfl

theorem inner_euclideanIdealBasis_traceDual (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (i j) :
    inner ℝ (euclideanIdealBasis I i) (dualEuclideanEmbedding K ((basisOfFractionalIdeal K I).traceDual j)) = if i = j then 1 else 0 := by
  rw [euclideanIdealBasis_apply, inner_euclideanEmbedding_dual, Basis.trace_mul_traceDual]
  split_ifs <;> simp

theorem exists_basis_eq_dualEuclideanEmbedding (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ b' : Basis (Free.ChooseBasisIndex ℤ I) ℝ (euclidean.mixedSpace K),
      ∀ j, b' j = dualEuclideanEmbedding K ((basisOfFractionalIdeal K I).traceDual j) := by
  have h : LinearIndependent ℝ fun j => dualEuclideanEmbedding K ((basisOfFractionalIdeal K I).traceDual j) :=
    LinearIndependent.of_pairwise_dual_eq_zero_one _ (fun i => innerₗ _ (euclideanIdealBasis I i))
      (fun i j hij => (inner_euclideanIdealBasis_traceDual I i j).trans (if_neg hij))
      (fun i => (inner_euclideanIdealBasis_traceDual I i i).trans (if_pos rfl))
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' _ h (finrank_eq_card_basis (euclideanIdealBasis I)).symm,
    fun j => by rw [coe_basisOfLinearIndependentOfCardEqFinrank']⟩

end AlgebraicNumberTheory
