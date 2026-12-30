import Mathlib

noncomputable section
namespace AlgebraicNumberTheory
open NumberField Complex
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

theorem norm_embedding_div_eq_one (w : InfinitePlace K) {a : K} (ha : a ≠ 0) :
    ‖w.embedding a / (w a : ℝ)‖ = 1 := by
  rw [norm_div, InfinitePlace.norm_embedding_eq, Complex.norm_real, Real.norm_of_nonneg (apply_nonneg w a),
    div_self ((map_ne_zero w).2 ha)]

theorem sum_mult_mul_log_eq_log_norm (a : K) (ha : a ≠ 0) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w a) = Real.log |(Algebra.norm ℚ a : ℚ)| := by
  have := InfinitePlace.prod_eq_abs_norm a
  rw [← Rat.cast_abs, ← this, Real.log_prod]
  · simp
  · intro w _; exact pow_ne_zero _ (InfinitePlace.pos_iff.2 ha).ne'

theorem card_infinitePlace_le_finrank (F : Type) [Field F] [NumberField F] :
    Fintype.card (InfinitePlace F) ≤ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ => Nat.one_le_iff_ne_zero.2 InfinitePlace.mult_ne_zero

theorem one_le_sum_mult_mul_sq (x : 𝓞 K) (hx : x ≠ 0) :
    1 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (w (x : K)) ^ 2 := by
  by_contra hh
  push Not at hh
  have hlt : ∀ w : InfinitePlace K, w (x : K) < 1 := fun w => by
    by_contra hw
    push Not at hw
    have h1 : (1 : ℝ) ≤ w.mult := by exact_mod_cast InfinitePlace.mult_pos
    have h2 : (w.mult : ℝ) * (w (x : K)) ^ 2 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (w (x : K)) ^ 2 :=
      Finset.single_le_sum (f := fun w : InfinitePlace K => (w.mult : ℝ) * (w (x : K)) ^ 2)
        (fun w _ => by positivity) (Finset.mem_univ w)
    nlinarith
  have w₁ : InfinitePlace K := Classical.arbitrary _
  have := InfinitePlace.one_le_of_lt_one (w := w₁) hx (fun z _ => hlt z)
  linarith [hlt w₁]

theorem prod_embeddings_above_place (w : InfinitePlace K) (x : K) (hx : x ≠ 0) :
    ∏ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w), φ x =
      (w.embedding x / ((w x : ℝ) : ℂ)) ^ (if w.IsReal then (1 : ℤ) else 0) * ((w x ^ w.mult : ℝ) : ℂ) := by
  have h0 : ((w x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (InfinitePlace.pos_iff.2 hx).ne'
  have e : Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w) =
      {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    conv_lhs => rw [← InfinitePlace.mk_embedding w, InfinitePlace.mk_eq_iff, ComplexEmbedding.conjugate,
      star_involutive.eq_iff]
  rw [e, InfinitePlace.mult]
  split_ifs with hw
  · rw [ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw)]
    simp [h0]
  · rw [Finset.prod_pair (by rwa [Ne, eq_comm, ← ComplexEmbedding.isReal_iff, ← InfinitePlace.isReal_iff])]
    rw [ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      InfinitePlace.norm_embedding_eq]
    simp

theorem log_absNorm_span_singleton_eq_sum (a : 𝓞 K) (ha : a ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {a}) : ℝ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (a : K)) := by
  rw [sum_mult_mul_log_eq_log_norm _ (RingOfIntegers.coe_ne_zero_iff.2 ha), Ideal.absNorm_span_singleton,
    ← Algebra.coe_norm_int]
  simp [Nat.cast_natAbs]

theorem eq_of_embedding_of_isReal_eq {w w' : InfinitePlace K} (hw : w.IsReal) (hw' : w'.IsReal)
    (h : InfinitePlace.embedding_of_isReal hw = InfinitePlace.embedding_of_isReal hw') : w = w' := by
  rw [← w.mk_embedding, ← w'.mk_embedding]
  congr 1
  ext x
  rw [← InfinitePlace.embedding_of_isReal_apply hw, ← InfinitePlace.embedding_of_isReal_apply hw', h]

omit [NumberField K] in
theorem exists_embedding_of_isReal_eq (φ : K →+* ℝ) :
    ∃ (w : InfinitePlace K) (hw : w.IsReal), InfinitePlace.embedding_of_isReal hw = φ := by
  have h : ComplexEmbedding.IsReal (Complex.ofRealHom.comp φ) := by
    rw [ComplexEmbedding.isReal_iff]; ext x; simp
  refine ⟨_, InfinitePlace.isReal_mk_iff.mpr h, ?_⟩
  ext x
  apply Complex.ofReal_injective
  rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal h]
  rfl

end AlgebraicNumberTheory
