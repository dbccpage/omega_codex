import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.TraceFormBound

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {d : ℕ}


theorem quadraticForm_nonneg_of_orthonormal {e : Fin d → Mat ℝ n} (h : Orth e) (Z) : 0 ≤ AdjointOffFrameNormSq e Z := by
  unfold AdjointOffFrameNormSq
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg fun i _ => sub_nonneg.2 (matrix_bessel_inequality h _)

theorem quadraticForm_eq_zero_iff_normalises {e : Fin d → Mat ℝ n} (h : Orth e) {Z} : AdjointOffFrameNormSq e Z = 0 ↔ Nrm (lin e) Z := by
  rw [normalises_span_iff]
  unfold AdjointOffFrameNormSq
  rw [← Finset.sum_sub_distrib,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (matrix_bessel_inequality h _))]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun i => matrix_bessel_eq_iff_mem_span h _

theorem abs_det_trace_le {e : Fin d → Mat ℝ n} (h : Orth e) :
    |(of fun i j => (e i * e j).trace).det| ≤ 1 := by
  have hM : (of fun i j => (e i * e j).trace : Matrix (Fin d) (Fin d) ℝ).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [of_apply, star_trivial]
    exact trace_mul_comm _ _
  rw [hM.det_eq_prod_eigenvalues, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  have hv := hM.mulVec_eigenvectorBasis i
  have hn : ‖hM.eigenvectorBasis i‖ = 1 := (hM.eigenvectorBasis).orthonormal.1 i
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
  have hvv : (⇑(hM.eigenvectorBasis i)) ⬝ᵥ (⇑(hM.eigenvectorBasis i)) = 1 := by
    simpa only [dotProduct, Real.norm_eq_abs, sq_abs, pow_two, abs_mul_abs_self] using hn
  have hq := orthonormal_frame_quadratic_form h (⇑(hM.eigenvectorBasis i))
  rw [hv, dotProduct_smul, hvv, smul_eq_mul, mul_one, one_pow] at hq
  simpa using (sq_le_one_iff_abs_le_one _).1 hq

theorem abs_det_trace_eq {e : Fin d → Mat ℝ n} (h : Orth e) (ht : ∀ X ∈ lin e, Xᵀ ∈ lin e) :
    |(of fun i j => (e i * e j).trace).det| = 1 := by
  have hMM : (of fun i j => (e i * e j).trace : Matrix (Fin d) (Fin d) ℝ) *
      (of fun i j => (e i * e j).trace) = 1 := by
    ext i k
    simp only [Matrix.mul_apply, of_apply, Matrix.one_apply]
    have hk := orthonormal_matrix_expansion h (ht _ (Submodule.subset_span ⟨k, rfl⟩))
    have h1 : ip (e i)ᵀ (e k)ᵀ = ∑ j, ip (e j) (e k)ᵀ * ip (e i)ᵀ (e j) := by
      conv_lhs => rw [hk]
      rw [frobeniusInner_sum_right]
      simp only [frobeniusInner_smul_right]
    rw [frobeniusInner_transpose_transpose, h i k] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobeniusInner_transpose_right, frobeniusInner_transpose_left, mul_comm]
  have h2 : (of fun i j => (e i * e j).trace : Matrix (Fin d) (Fin d) ℝ).det *
      (of fun i j => (e i * e j).trace : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
    rw [← det_mul, hMM, det_one]
  have h3 : |(of fun i j => (e i * e j).trace : Matrix (Fin d) (Fin d) ℝ).det| *
      |(of fun i j => (e i * e j).trace : Matrix (Fin d) (Fin d) ℝ).det| = 1 := by
    rw [← abs_mul, h2, abs_one]
  rcases mul_self_eq_one_iff.1 h3 with h4 | h4
  · exact h4
  · have := abs_nonneg (of fun i j => (e i * e j).trace : Matrix (Fin d) (Fin d) ℝ).det
    linarith

section lmC26b

noncomputable def minimisedFrameFunction (g d : ℕ) (e : Fin d → Mat ℝ (g + g)) : ℝ :=
  ∑ i, (AdjointOffFrameNormSq e (sym (e i)) + AdjointOffFrameNormSq e (StandardAlternatingMatrix₂ ℝ g * sym (e i)))

def subalgebraFrameSet (g d : ℕ) (a : ℝ) : Set (Fin d → Mat ℝ (g + g)) :=
  {e | Orth e ∧ (∀ i, IsInSymplecticLieAlgebra (e i)) ∧
    (∀ i j, e i * e j - e j * e i = ∑ k, ip (e k) (e i * e j - e j * e i) • e k) ∧
    |(of fun i j => (e i * e j).trace).det| ≤ a}

theorem continuous_minimisedFrameFunction (g d : ℕ) : Continuous (minimisedFrameFunction g d) := by
  unfold minimisedFrameFunction AdjointOffFrameNormSq ip sym
  fun_prop

theorem isClosed_subalgebraFrameSet (g d : ℕ) (a : ℝ) : IsClosed (subalgebraFrameSet g d a) := by
  have h1 : IsClosed {e : Fin d → Mat ℝ (g + g) | Orth e} := by
    simp only [Orth, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (by unfold ip; fun_prop) continuous_const
  have h2 : IsClosed {e : Fin d → Mat ℝ (g + g) | ∀ i, IsInSymplecticLieAlgebra (e i)} := by
    simp only [IsInSymplecticLieAlgebra, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {e : Fin d → Mat ℝ (g + g) |
      ∀ i j, e i * e j - e j * e i = ∑ k, ip (e k) (e i * e j - e j * e i) • e k} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (by fun_prop) (by unfold ip; fun_prop)
  have h4 : IsClosed {e : Fin d → Mat ℝ (g + g) |
      |(of fun i j => (e i * e j).trace).det| ≤ a} :=
    isClosed_le (continuous_abs.comp (Continuous.matrix_det
      (continuous_matrix fun i j => by simp only [of_apply]; fun_prop))) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem isCompact_subalgebraFrameSet (g d : ℕ) (a : ℝ) : IsCompact (subalgebraFrameSet g d a) := by
  have hK : IsCompact ((fun f : Fin d → Fin (g + g) → Fin (g + g) → ℝ =>
      fun i => (Matrix.of (f i) : Mat ℝ (g + g))) ''
      Set.univ.pi fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_Icc).image
      (continuous_pi fun i => continuous_matrix fun k l => by simp only [of_apply]; fun_prop)
  refine hK.of_isClosed_subset (isClosed_subalgebraFrameSet g d a) fun e he => ⟨fun i => e i, ?_, rfl⟩
  intro i _ k _ l _
  exact abs_le.1 (orthonormal_matrix_entry_le_one he.1 i k l)

theorem bracket_expansion_of_subalgebra {e : Fin d → Mat ℝ (g + g)} (ho : Orth e) (hs : SubAlg (lin e)) :
    (∀ i, IsInSymplecticLieAlgebra (e i)) ∧
      ∀ i j, e i * e j - e j * e i = ∑ k, ip (e k) (e i * e j - e j * e i) • e k :=
  ⟨fun i => hs.1 _ (Submodule.subset_span ⟨i, rfl⟩), fun i j => orthonormal_matrix_expansion ho
    (hs.2 _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨j, rfl⟩))⟩

theorem subalgebra_of_bracket_expansion {e : Fin d → Mat ℝ (g + g)} (hsp : ∀ i, IsInSymplecticLieAlgebra (e i))
    (hbr : ∀ i j, e i * e j - e j * e i = ∑ k, ip (e k) (e i * e j - e j * e i) • e k) :
    SubAlg (lin e) := by
  have hb : ∀ i j, e i * e j - e j * e i ∈ lin e := fun i j => by
    rw [hbr i j]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  constructor
  · intro X hX
    unfold lin at hX
    induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hsp i
    | zero => simp [IsInSymplecticLieAlgebra]
    | add x y _ _ hx hy =>
      unfold IsInSymplecticLieAlgebra at *
      calc (x + y)ᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * (x + y)
          = (xᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * x) + (yᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * y) := by
            rw [transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
        _ = 0 := by rw [hx, hy, add_zero]
    | smul c x _ hx =>
      unfold IsInSymplecticLieAlgebra at *
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
  · intro X hX Y hY
    exact commutator_mem_of_mem_span (lin e) (Set.range e) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hb i j) X hX Y hY

theorem minimisedFrameFunction_pos {a : ℝ} (ha : a < 1) {e : Fin d → Mat ℝ (g + g)} (he : e ∈ subalgebraFrameSet g d a) :
    0 < minimisedFrameFunction g d e := by
  obtain ⟨ho, hsp, hbr, hdet⟩ := he
  have hsa : SubAlg (lin e) := subalgebra_of_bracket_expansion hsp hbr
  have hnn : ∀ i, 0 ≤ AdjointOffFrameNormSq e (sym (e i)) + AdjointOffFrameNormSq e (StandardAlternatingMatrix₂ ℝ g * sym (e i)) :=
    fun i => add_nonneg (quadraticForm_nonneg_of_orthonormal ho _) (quadraticForm_nonneg_of_orthonormal ho _)
  by_contra hle
  push_neg at hle
  have h0 : minimisedFrameFunction g d e = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ => hnn i)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 h0
  have hparts : ∀ i, Nrm (lin e) (sym (e i)) ∧ Nrm (lin e) (StandardAlternatingMatrix₂ ℝ g * sym (e i)) := fun i => by
    have h5 := hz i (Finset.mem_univ _)
    have h6 := quadraticForm_nonneg_of_orthonormal ho (sym (e i))
    have h7 := quadraticForm_nonneg_of_orthonormal ho (StandardAlternatingMatrix₂ ℝ g * sym (e i))
    exact ⟨(quadraticForm_eq_zero_iff_normalises ho).1 (by linarith), (quadraticForm_eq_zero_iff_normalises ho).1 (by linarith)⟩
  have hall : ∀ X ∈ lin e, Nrm (lin e) (sym X) ∧ Nrm (lin e) (StandardAlternatingMatrix₂ ℝ g * sym X) := by
    intro X hX
    unfold lin at hX
    induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hparts i
    | zero =>
      rw [symmetrisation_zero, Matrix.mul_zero]
      exact ⟨normalises_zero _, normalises_zero _⟩
    | add x y _ _ hx hy =>
      rw [symmetrisation_add, Matrix.mul_add]
      exact ⟨normalises_add hx.1 hy.1, normalises_add hx.2 hy.2⟩
    | smul c x _ hx =>
      rw [symmetrisation_smul, Matrix.mul_smul]
      exact ⟨normalises_smul c hx.1, normalises_smul c hx.2⟩
  have ht := (normalises_of_parts hsa hall).1
  have := abs_det_trace_eq ho ht
  linarith

end lmC26b

theorem exists_drift (g d : ℕ) {a : ℝ} (ha : a < 1) : ∃ c > (0 : ℝ), ∀ e : Fin d → Mat ℝ (g + g),
    Orth e → SubAlg (lin e) → |(of fun i j => (e i * e j).trace).det| ≤ a →
    ∃ X ∈ lin e, nm X ≤ 1 ∧ c ≤ AdjointOffFrameNormSq e (sym X) + AdjointOffFrameNormSq e (StandardAlternatingMatrix₂ ℝ g * sym X) := by
  have hSub : ∀ e : Fin d → Mat ℝ (g + g), Orth e → SubAlg (lin e) →
      |(of fun i j => (e i * e j).trace).det| ≤ a → e ∈ subalgebraFrameSet g d a := fun e ho hs hdet =>
    ⟨ho, (bracket_expansion_of_subalgebra ho hs).1, (bracket_expansion_of_subalgebra ho hs).2, hdet⟩
  by_cases hne : (subalgebraFrameSet g d a).Nonempty
  · obtain ⟨e₀, he₀, hmin⟩ :=
      (isCompact_subalgebraFrameSet g d a).exists_isMinOn hne (continuous_minimisedFrameFunction g d).continuousOn
    have h0 := minimisedFrameFunction_pos ha he₀
    have hs : (0 : ℝ) < (((g + g : ℕ) : ℝ) ^ 2 + 1)⁻¹ := by positivity
    refine ⟨((((g + g : ℕ) : ℝ) ^ 2 + 1)⁻¹) ^ 2 * (minimisedFrameFunction g d e₀ / (d + 1)), by positivity, ?_⟩
    intro e ho hsa hdet
    have hle : minimisedFrameFunction g d e₀ ≤ minimisedFrameFunction g d e := hmin (hSub e ho hsa hdet)
    have hlt : ∑ _i : Fin d, minimisedFrameFunction g d e₀ / (d + 1) <
        ∑ i, (AdjointOffFrameNormSq e (sym (e i)) + AdjointOffFrameNormSq e (StandardAlternatingMatrix₂ ℝ g * sym (e i))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h8 : (d : ℝ) * (minimisedFrameFunction g d e₀ / (d + 1)) < minimisedFrameFunction g d e₀ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      exact h8.trans_le hle
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hlt
    refine ⟨((((g + g : ℕ) : ℝ) ^ 2 + 1)⁻¹) • e i,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), entryNorm_inv_smul_orthonormal_le_one ho i, ?_⟩
    rw [symmetrisation_smul, Matrix.mul_smul, quadraticForm_matrix_smul, quadraticForm_matrix_smul, ← mul_add]
    exact mul_le_mul_of_nonneg_left hi.le (by positivity)
  · exact ⟨1, one_pos, fun e ho hs hdet => absurd ⟨e, hSub e ho hs hdet⟩ hne⟩

end MumfordTateTateForms
