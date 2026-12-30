import Gln.ForMathlib.Field.Adjoin
import Gln.ForMathlib.Height.Roots
import Gln.ForMathlib.NumberField.Discriminant.Bounds
import Gln.ForMathlib.NumberField.Place.AbsoluteValue
later_mathlib

open Module Real IsDedekindDomain HeightOneSpectrum

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

noncomputable def Place.proximity (w : Place K) (a b : K) : ℝ :=
  w.arch * log 2 + (log⁺ (w.abs a) + log⁺ (w.abs b)) - log (w.abs (a - b))

theorem Place.exp_neg_proximity (w : Place K) {a b : K} (ne : a ≠ b) : exp (-w.proximity a b) =
    w.abs (a - b) / (2 ^ w.arch * (max 1 (w.abs a) * max 1 (w.abs b))) := by
  simp [proximity, exp_sub, exp_add, exp_nat_mul, exp_log, sub_ne_zero.2 ne, posLog_eq_log_max_one]

theorem Place.proximity_nonneg (w : Place K) {a b : K} (ne : a ≠ b) : 0 ≤ w.proximity a b := by
  grw [← neg_nonpos, ← exp_le_one_iff, w.exp_neg_proximity ne, div_le_one (by positivity),
    sub_eq_add_neg, w.abs_add_le_two_pow_arch_mul_max, w.abs.map_neg]
  gcongr
  exact max_le (by grw [← le_max_left 1 (w.abs b), mul_one, ← le_max_right])
    (by grw [← le_max_left 1 (w.abs a), one_mul, ← le_max_right])

theorem differentSize_le_sum_proximity {N : Type*} [Field N] [NumberField N] [Algebra K N]
    [Algebra L N] (trace_eq : ∀ x, algebraMap K N (Algebra.trace K L x) = ∑ τ : L →ₐ[K] N, τ x)
    {ι : L →ₐ[K] N} (hι : ι = algebraMap L N) {E : Finset (L →ₐ[K] N)} (hE : ∀ σ ≠ ι, σ ∈ E)
    {t : (L →ₐ[K] N) → L} (moves : ∀ σ ∈ E, ι (t σ) ≠ σ (t σ)) (u : Place N) :
    (u.under L).differentSize K ≤ ∑ σ ∈ E, u.proximity (ι (t σ)) (σ (t σ)) := by
  have nonneg (σ) (hσ : σ ∈ E) := u.proximity_nonneg (moves σ hσ)
  obtain u | v := u
  ·
    exact Finset.sum_nonneg nonneg
  set u := Place.finite v
  have integral (σ : L →ₐ[K] N) : ∃ x, u.abs (ι x) ≤ 1 ∧ u.abs (ι (t σ) - σ (t σ)) /
      (max 1 (u.abs (ι (t σ))) * max 1 (u.abs (σ (t σ)))) ≤ u.abs (ι x - σ x) := by
    obtain le | lt := le_or_gt (u.abs (ι (t σ))) 1
    · exact ⟨t σ, le, by grw [← le_max_left, ← le_max_left, mul_one, div_one]⟩
    have ne : t σ ≠ 0 := fun zero ↦ lt.not_ge (by simp [zero])
    refine ⟨(t σ)⁻¹, by simpa using inv_le_one_of_one_le₀ lt.le, ?_⟩
    grw [← le_max_right, ← le_max_right, u.abs.map_sub] <;> simp [inv_sub_inv, ne]
  choose x integral apart using integral
  have below : (Place.finite (v.under (𝓞 L))).IsBelow u.abs := u.abs_algebraMap
  obtain ⟨c, s, ord_c, subset : s ⊆ E, divides⟩ := exists_different_dvd_prod_sub trace_eq
    (hι ▸ below.comap_valuationSubring) integral fun σ ne _ ↦ ⟨σ, hE σ ne, rfl⟩
  replace divides : u.abs (∏ σ ∈ s, (ι (x σ) - σ (x σ))) ≤ u.abs (ι c) :=
    AbsoluteValue.valuation_le_valuation_iff.1 (by simpa using divides)
  have size : log (u.abs (ι c)) = -(u.under L).differentSize K := by
    simp [show ι c = _ from congr($hι c), u, Place.log_abs_finite, ord_c]
  rw [← neg_le_neg_iff, ← size, ← exp_le_exp]
  calc _ ≤ exp (-∑ σ ∈ s, u.proximity (ι (t σ)) (σ (t σ))) := by
        grw [s.sum_le_sum_of_subset_of_nonneg subset fun σ hσ _ ↦ nonneg σ hσ]
    _ ≤ u.abs (∏ σ ∈ s, (ι (x σ) - σ (x σ))) := by
        rw [← Finset.sum_neg_distrib, exp_sum, map_prod]
        gcongr with σ hσ
        simpa [u.exp_neg_proximity (moves σ (subset hσ)), u] using apart σ
    _ ≤ exp (log (u.abs (ι c))) := divides.trans (le_exp_log _)

theorem logRootDiscr_le_of_generators_height_le {T : Set L} (hT : IntermediateField.adjoin K T = ⊤)
    {H : ℝ} (height_le : ∀ t ∈ T, absLogHeight₁ t ≤ H) :
    logRootDiscr L ≤ logRootDiscr K + 2 * (finrank K L - 1) * (H + 1) := by
  classical
  let N := IntermediateField.normalClosure K L (AlgebraicClosure L)
  have : NumberField N := .of_module_finite K N
  let e := normalClosure.algHomEquiv K L (AlgebraicClosure L)
  have trace_eq (x) : algebraMap K N (Algebra.trace K L x) = ∑ τ : L →ₐ[K] N, τ x := by
    ext
    simpa [← e.sum_comp] using! trace_eq_sum_embeddings (AlgebraicClosure L) (K := K) (x := x)
  let ι := IsScalarTower.toAlgHom K L N
  let E := Finset.univ.erase ι
  have moved (σ) (ne : σ ∈ E) : ∃ t ∈ T, ι t ≠ σ t := by
    contrapose! ne with fixed
    simp [E, AlgHom.ext_of_adjoin_eq_top (IntermediateField.adjoin_eq_top_iff.mp hT) fixed]
  choose! t mem moves using moved
  let f (σ : L →ₐ[K] N) (u : Place N) := u.proximity (ι (t σ)) (σ (t σ))
  have finite (σ) : (f σ).HasFiniteSupport := by
    unfold f Place.proximity
    fun_prop
  have height (σ) (ne : σ ∈ E) : placeAverage (f σ) ≤ 2 * (H + 1) := by
    unfold f Place.proximity
    rw [placeAverage_sub, placeAverage_add, placeAverage_add, placeAverage_log_abs]
    simp only [← absLogHeight₁_eq_placeAverage, absLogHeight₁_map, placeAverage_arch_mul]
    linarith [height_le _ (mem σ ne), log_two_lt_d9]
  rw [← sub_le_iff_le_add']
  calc logRootDiscr L - logRootDiscr K
      = placeAverage fun u : Place N ↦ (u.under L).differentSize K := by
        rw [← placeAverage_differentSize, ← placeAverage_under N]
    _ ≤ placeAverage fun u ↦ ∑ σ ∈ E, f σ u :=
        placeAverage_mono (differentSize_le_sum_proximity trace_eq rfl (by simp [E]) moves)
          (Place.hasFiniteSupport_comp_under N (by fun_prop))
    _ = ∑ σ ∈ E, placeAverage (f σ) := by rw [placeAverage_sum]
    _ ≤ 2 * (finrank K L - 1) * (H + 1) := by
        grw [E.sum_le_card_nsmul _ _ height, Finset.card_erase_of_mem (Finset.mem_univ ι),
          Finset.card_univ, Fintype.card_congr e, AlgHom.card, nsmul_eq_mul,
          Nat.cast_pred finrank_pos]
        exact le_of_eq (by ring)

theorem log_abs_discr_le_of_generators_height_le {T : Set L} (hT : IntermediateField.adjoin ℚ T = ⊤)
    {H : ℝ} (hH : 0 ≤ H) (height_le : ∀ t ∈ T, absLogHeight₁ t ≤ H) :
    log |(discr L : ℝ)| ≤ 2 * finrank ℚ L ^ 2 * (H + 1) := by
  grw [← finrank_mul_logRootDiscr L, logRootDiscr_le_of_generators_height_le hT height_le,
    logRootDiscr_rat]
  nlinarith [(finrank ℚ L).cast_nonneg (α := ℝ)]

theorem degreeDiscrError_le_of_generators_height_le {T : Set L}
    (hT : IntermediateField.adjoin ℚ T = ⊤) {H : ℝ} (hH : 0 ≤ H)
    (height_le : ∀ t ∈ T, absLogHeight₁ t ≤ H) {B : ℕ} (hB : 3 ≤ B) :
    degreeDiscrError L B ≤ 3 * (finrank ℚ L ^ B * (H + 1)) := by
  have one_le : (1 : ℝ) ≤ finrank ℚ L := mod_cast finrank_pos
  calc degreeDiscrError L B ≤ finrank ℚ L ^ B + 2 * finrank ℚ L * (H + 1) := by
        grw [degreeDiscrError_le, logRootDiscr_le_of_generators_height_le hT height_le,
          logRootDiscr_rat, zero_add, sub_le_self _ zero_le_one]
    _ ≤ _ := by nlinarith [le_self_pow₀ one_le (n := B) (by omega)]

end NumberField
