import Gln.ForMathlib.NumberField.Galois.AdjoinDegree
import Gln.ForMathlib.Elimination.DegreeHeightBounds
import Gln.ForMathlib.Height.Northcott
import Gln.ForMathlib.Elimination.Arithmetic.HeightBound
import Gln.ForMathlib.Elimination.Root.ChangeOfBasis
later_mathlib

open Set Height NumberField MvPolynomial

namespace Size

variable {σ : GrowthScale} {s g : ℕ}

theorem natDegree_minpoly_le_of_mem_smallRoots {k K : Type*} [Field k] [Field K] [Algebra k K]
    {a : K} (ha : a ∈ smallRoots g (range (algebraMap k K))) :
    IsIntegral k a ∧ (minpoly k a).natDegree ≤ g := by
  obtain ⟨p, small, ne,
    root⟩ : ∃ p ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' (univ : Set k))),
      p ≠ 0 ∧ p.aeval a = 0 := by
    rw [← image_univ] at ha
    simpa [smallRoots, ← image_polynomialMap_smallPolyValues, -image_univ] using ha
  exact ⟨IsAlgebraic.isIntegral ⟨p, ne, root⟩, (Polynomial.natDegree_le_of_dvd
    (minpoly.dvd k a root) ne).trans (natDegree_le_of_mem_smallPolyValues small)⟩

theorem finrank_adjoin_le_of_subset_smallRoots {k K : Type*} [Field k] [Field K] [Algebra k K]
    {T : Finset K} (hT : ↑T ⊆ smallRoots g (range (algebraMap k K))) :
    FiniteDimensional k (IntermediateField.adjoin k (T : Set K)) ∧
      Module.finrank k (IntermediateField.adjoin k (T : Set K)) ≤ g ^ T.card := by
  choose integral natDegree_le using fun a (ha : a ∈ T) ↦
    natDegree_minpoly_le_of_mem_smallRoots (hT ha)
  refine ⟨IntermediateField.finiteDimensional_adjoin integral, ?_⟩
  simpa using IntermediateField.finrank_adjoin_le_pow_ncard T.finite_toSet integral natDegree_le

theorem finrank_adjoin_range_le {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι]
    {S : Set K} {x : ι → K}
    (hS : S ⊆ range (algebraMap k K)) (card : Fintype.card ι ≤ σ.dim s)
    (hx : ∀ i, x i ∈ smallRoots (σ s) S) :
    FiniteDimensional k (IntermediateField.adjoin k (range x)) ∧
      Module.finrank k (IntermediateField.adjoin k (range x)) ≤ σ (s + 1) := by
  classical
  rw [← Fintype.coe_image_univ]
  exact (finrank_adjoin_le_of_subset_smallRoots (Finset.forall_mem_image.2 fun i _ ↦
    smallRoots_mono le_rfl hS (hx i))).imp_right
    (·.trans (σ.pow_le_size_succ_of_le_dim le_rfl (Finset.card_image_le.trans card)))

open IntermediateField in
theorem normal_and_finrank_le_adjoin_smallRoots {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] (hσ : σ.Absorbs id) {Y : Set Ω} (finite : Y.Finite) (card : Y.ncard ≤ σ.dim s)
    (hY : Y ⊆ range (algebraMap k Ω)) :
    Normal k (adjoin k (smallRoots (σ s) Y)) ∧ FiniteDimensional k (adjoin k (smallRoots (σ s) Y)) ∧
      Module.finrank k (adjoin k (smallRoots (σ s) Y)) ≤ σ (s + 10) := by
  have small : smallRoots (σ s) Y ⊆ smallRoots (σ s) (range (algebraMap k Ω)) :=
    smallRoots_mono le_rfl hY
  obtain ⟨finite, few⟩ := ncard_smallRoots_le finite card
  obtain ⟨T, hT⟩ := finite.exists_finset_coe
  have card_T : T.card ≤ σ.dim (s + 7) :=
    hσ.le_dim_succ_of_le_size (hσ.le_of_le_two_pow (by simpa [← hT] using few))
  obtain ⟨finiteDimensional, degree⟩ :=
    finrank_adjoin_le_of_subset_smallRoots (hT.subset.trans small)
  rw [hT] at finiteDimensional degree
  refine ⟨normal_iff.2 fun x => ⟨.of_finite k x, ?_⟩, finiteDimensional, degree.trans (by small)⟩
  rw [minpoly_eq]
  refine splits_of_mem_adjoin k Ω (fun a ha => ?_) x.2
  have integral := (natDegree_minpoly_le_of_mem_smallRoots (small ha)).1
  exact ⟨integral, splits_of_splits (IsAlgClosed.splits _) fun b hb => subset_adjoin _ _
    (mem_smallRoots_of_isConjRoot hY ((isConjRoot_iff_mem_minpoly_rootSet integral).2 hb) ha)⟩

theorem absLogHeight₁_le_of_mem_smallRoots_empty {K : Type*} [Field K] [CharZero K] {a : K}
    (ha : a ∈ smallRoots g ∅) : absLogHeight₁ a ≤ 2 * g := by
  lift a to algebraicClosure ℚ K using
    mem_algebraicClosure_iff.2 (isAlgebraic_of_mem_smallRoots_of_isAlgebraic (by simp) ha)
  have root : a ∈ smallRoots g (∅ : Finset (algebraicClosure ℚ K)) :=
    (map_mem_smallRoots_iff (algebraMap _ K).injective).1 (by simpa using! ha)
  simpa using absLogHeight₁_le_sum_of_mem_smallRoots root

open Polynomial in
theorem exists_isSignedMonomialSum_aeval_eq_zero {K : Type*} [Field K] [CharZero K] {a : K}
    {d B : ℕ}
    (algebraic : IsAlgebraic ℚ a) (deg : (minpoly ℚ a).natDegree ≤ d) (ha : absLogHeight₁ a ≤ B) :
    ∃ f : ℤ[X], f ≠ 0 ∧ f.aeval a = 0 ∧ IsSignedMonomialSum {.X}
    (2 ^ (d + 2 * (d * (B + 1)))) d f := by
  obtain ⟨f, f_ne, root, degree_eq, coeff_le⟩ := exists_int_aeval_eq_zero_abs_coeff_le algebraic
  have natAbs_le (i) : (f.coeff i).natAbs ≤ 2 ^ (2 * (d * (B + 1))) := by
    have nonneg := absLogHeight₁_nonneg a
    rify
    calc |(f.coeff i : ℝ)| ≤ Real.exp 1 ^ (d * (B + 1)) := by
          grw [coeff_le, degree_eq, deg, ha, Real.log_two_le_one, Real.exp_one_pow]
          simp
      _ ≤ 2 ^ (2 * (d * (B + 1))) := by
          rw [pow_mul _ 2]
          gcongr
          linarith [Real.exp_one_lt_three]
  have term (i) (hi : i ∈ Finset.range (d + 1)) :
      IsSignedMonomialSum {.X} (2 ^ (2 * (d * (B + 1)))) d (.C (f.coeff i) * .X ^ i : ℤ[X]) := by
    have h : IsSignedMonomialSum {(.X : ℤ[X])} _ _ _ := ((IsSignedMonomialSum.intCast _).mono (natAbs_le i) le_rfl).mul
      ((IsSignedMonomialSum.pow_of_mem (Set.mem_singleton _) i).mono le_rfl (Finset.mem_range_succ_iff.1 hi))
    simpa using h
  refine ⟨f, f_ne, root, ?_⟩
  rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (degree_eq.trans_le deg)), pow_add]
  exact (IsSignedMonomialSum.sum term).mono (by simpa using Nat.lt_two_pow_self) le_rfl

theorem mem_smallRoots_empty_of_absLogHeight₁_le {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {a : K} (deg : (minpoly ℚ a).natDegree ≤ σ s)
    (ha : absLogHeight₁ a ≤ σ s) : a ∈ smallRoots (σ (s + 2)) ∅ := by
  obtain ⟨f, f_ne, root, small⟩ :=
    exists_isSignedMonomialSum_aeval_eq_zero (Algebra.IsAlgebraic.isAlgebraic a) deg ha
  have size_le : σ s + 2 * (σ s * (σ s + 1)) ≤ σ (s + 2) :=
    calc _ ≤ (2 * 2) * (σ s * σ s) := by nlinarith [σ.two_le s]
      _ ≤ σ (s + 2) :=
        GrowthScale.mul_le (GrowthScale.mul_le (σ.two_le s) (σ.two_le s)) (σ.mul_self_le s)
  exact ⟨f.map (algebraMap ℤ K), map_mem_smallPolyValues (Polynomial.mapRingHom _) (by simp)
    (small.mem_smallPolyValues (by gcongr) (le_of_add_le_left size_le)),
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 f_ne, (Polynomial.eval_map_algebraMap ..).trans root⟩

theorem exceptional_of_absLogHeight₁_le {F ι : Type} [Field F] [NumberField F] {x : ι → F} (i : ι)
    (finrank_le : Module.finrank ℚ F ≤ σ s) (hx : absLogHeight₁ (x i) ≤ σ s) :
    Exceptional (σ (s + 2)) x :=
  hasSmallRelation_empty_iff_exceptional.mp <|
    .of_comp (e := fun _ : Unit ↦ i) (mem_smallRoots_iff_hasSmallRelation.mp
    (mem_smallRoots_empty_of_absLogHeight₁_le ((minpoly.natDegree_le _).trans finrank_le) hx))
    (Function.injective_of_subsingleton _)

theorem exists_absLogHeight₁_le_and_mem_smallRoots {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L]
    (size : Module.finrank K L ≤ σ s) (a : L) : ∃ y : Fin (Module.finrank K L + 1) → K,
      (∀ j, absLogHeight₁ (y j) ≤ σ s * (absLogHeight₁ a + 1)) ∧ a ∈ smallRoots (σ (s + 2))
      (range (algebraMap K L ∘ y)) := by
  let μ := minpoly K a
  let y (j : Fin (Module.finrank K L + 1)) := μ.coeff j
  have degree : μ.natDegree ≤ Module.finrank K L := minpoly.natDegree_le a
  have coeff_mem (j) : (μ.map (algebraMap K L)).coeff j ∈ smallPolyValues (σ s)
    (range (algebraMap K L ∘ y)) := by
    obtain le | lt := le_or_gt j (Module.finrank K L)
    · exact mem_smallPolyValues_of_mem ⟨⟨j, by omega⟩, (μ.coeff_map ..).symm⟩
    · simp [μ.coeff_eq_zero_of_natDegree_lt (degree.trans_lt lt), zero_mem_smallPolyValues]
  have root : a ∈ smallRoots (σ s + 2 * σ s) (range (algebraMap K L ∘ y)) :=
    ⟨_, polynomial_mem_smallPolyValues_of_coeff (by simpa using degree.trans size) coeff_mem,
      by simp [μ, minpoly.ne_zero_of_finite], by simp [μ]⟩
  have nonneg := absLogHeight₁_nonneg a
  refine ⟨y, fun j ↦ ?_, smallRoots_mono (by small) le_rfl root⟩
  grw [absLogHeight₁_le_affineLogHeight y j, affineLogHeight_coeff_minpoly_le (.of_finite K a),
    Real.log_two_le_one, degree, size]

end Size
