import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {d : ℕ}

section CGramAux

open InnerProductSpace

noncomputable def innerProductBilinForm (n : ℕ) : LinearMap.BilinForm ℝ (Mat ℝ n) :=
  LinearMap.mk₂ ℝ ip
    (fun X X' Y => by simp [ip, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add])
    (fun c X Y => by simp [ip, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul])
    (fun X Y Y' => by simp [ip, Matrix.mul_add, Matrix.trace_add])
    (fun c X Y => by simp [ip, Matrix.mul_smul, Matrix.trace_smul])

@[simp] theorem innerProductBilinForm_apply (X Y : Mat ℝ n) : innerProductBilinForm n X Y = ip X Y := rfl

noncomputable def matrixTraceBilinForm (n : ℕ) : LinearMap.BilinForm ℝ (Mat ℝ n) :=
  LinearMap.mk₂ ℝ (fun X Y => (X * Y).trace)
    (fun X X' Y => by simp [Matrix.add_mul, Matrix.trace_add])
    (fun c X Y => by simp [Matrix.smul_mul, Matrix.trace_smul])
    (fun X Y Y' => by simp [Matrix.mul_add, Matrix.trace_add])
    (fun c X Y => by simp [Matrix.mul_smul, Matrix.trace_smul])

@[simp] theorem matrixTraceBilinForm_apply (X Y : Mat ℝ n) : matrixTraceBilinForm n X Y = (X * Y).trace := rfl

theorem cg_gram_change (β : LinearMap.BilinForm ℝ (Mat ℝ n)) (f c : Fin d → Mat ℝ n)
    (A : Mat ℝ d) (hc : ∀ j, c j = ∑ i, A i j • f i) :
    (of fun i j => β (c i) (c j)) = Aᵀ * (of fun i j => β (f i) (f j)) * A := by
  ext i j
  simp only [hc, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

noncomputable def cgPhi (n : ℕ) : Mat ℝ n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  ((LinearEquiv.curry ℝ ℝ (Fin n) (Fin n)).symm).trans (WithLp.linearEquiv 2 ℝ _).symm

@[simp] theorem cgPhi_apply (X : Mat ℝ n) (p : Fin n × Fin n) : (cgPhi n X).ofLp p = X p.1 p.2 :=
  rfl

theorem cgPhi_inner (X Y : Mat ℝ n) : inner ℝ (cgPhi n X) (cgPhi n Y) = ip X Y := by
  simp [cgPhi_apply, PiLp.inner_apply, ip, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem cg_conj_cancel {s : Mat ℝ n} (hs : IsUnit s.det) (X : Mat ℝ n) :
    s⁻¹ * (s * X * s⁻¹) * s = X := by
  simp only [← mul_assoc, Matrix.nonsing_inv_mul s hs, one_mul]
  rw [mul_assoc, Matrix.nonsing_inv_mul s hs, mul_one]

theorem cg_trace_conj {s : Mat ℝ n} (hs : IsUnit s.det) (X : Mat ℝ n) :
    (s * X * s⁻¹).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul s hs, one_mul]

theorem cg_conj_mem (p q : Mat ℝ n) {b : Fin d → Mat ℝ n} {X : Mat ℝ n} (hX : X ∈ lin b) :
    p * X * q ∈ lin (fun j => p * b j * q) := by
  unfold lin at *
  induction hX using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact Submodule.subset_span ⟨j, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ a hx

theorem linearIndependent_matrix_conj {s : Mat ℝ n} (hs : IsUnit s) {b : Fin d → Mat ℝ n}
    (h : LinearIndependent ℝ b) : LinearIndependent ℝ (fun j => s * b j * s⁻¹) := by
  have hsd := (Matrix.isUnit_iff_isUnit_det s).mp hs
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro y hy
  apply h y
  have h2 : s⁻¹ * (∑ j, y j • (s * b j * s⁻¹)) * s = ∑ j, y j • b j := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, cg_conj_cancel hsd]
  rw [← h2, hy]
  simp

theorem matrixInner_sum_smul_of_orthonormal {e : Fin d → Mat ℝ n} (he : Orth e) (z : Fin d → ℝ) (j : Fin d) :
    ip (e j) (∑ l, z l • e l) = z j := by
  rw [← innerProductBilinForm_apply, map_sum]
  simp [he j]

theorem linearIndependent_of_matrix_orthonormal {e : Fin d → Mat ℝ n} (he : Orth e) : LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]
  intro y hy j
  have := matrixInner_sum_smul_of_orthonormal he y j
  rw [hy] at this
  simp [ip] at this
  linarith

theorem cg_core {c : Fin d → Mat ℝ n} (hc : LinearIndependent ℝ c) :
    ∃ (e : Fin d → Mat ℝ n) (A : Mat ℝ d), Orth e ∧ (∀ j, c j = ∑ i, A i j • e i) ∧
      A.det ≠ 0 ∧ (∀ i, e i ∈ lin c) := by
  have hvli : LinearIndependent ℝ (fun j => cgPhi n (c j)) :=
    hc.map' (cgPhi n).toLinearMap (cgPhi n).ker
  have hu : Orthonormal ℝ (gramSchmidtNormed ℝ (fun j => cgPhi n (c j))) :=
    gramSchmidtNormed_orthonormal hvli
  have hspan : Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ (fun j => cgPhi n (c j)))) =
      Submodule.span ℝ (Set.range (fun j => cgPhi n (c j))) := by
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  generalize gramSchmidtNormed ℝ (fun j => cgPhi n (c j)) = u at hu hspan
  have hmem : ∀ j, ∃ a : Fin d → ℝ, ∑ i, a i • u i = cgPhi n (c j) := fun j => by
    rw [← Submodule.mem_span_range_iff_exists_fun, hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose a ha using hmem
  have hmem' : ∀ i, ∃ a : Fin d → ℝ, ∑ j, a j • cgPhi n (c j) = u i := fun i => by
    rw [← Submodule.mem_span_range_iff_exists_fun, ← hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose a' ha' using hmem'
  have hce : ∀ j, c j = ∑ i, (of fun i j => a j i : Mat ℝ d) i j • (cgPhi n).symm (u i) := by
    intro j
    have := congrArg (cgPhi n).symm (ha j)
    simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at this
    simpa [of_apply] using this.symm
  refine ⟨fun i => (cgPhi n).symm (u i), of fun i j => a j i, ?_, hce, ?_, ?_⟩
  · intro i j
    rw [← cgPhi_inner]
    simp only [LinearEquiv.apply_symm_apply]
    exact orthonormal_iff_ite.mp hu i j
  · intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hy0
    have hsum : ∑ j, y j • c j = 0 := by
      have h1 : ∀ j, y j • c j = ∑ i, (y j * a j i) • (cgPhi n).symm (u i) := fun j => by
        rw [hce j, Finset.smul_sum]
        simp only [of_apply, smul_smul]
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
      have hz : ∀ i, ∑ j, y j * a j i = 0 := fun i => by
        have := congrFun hy i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using this
      simp_rw [← Finset.sum_smul, hz, zero_smul, Finset.sum_const_zero]
    exact funext (Fintype.linearIndependent_iff.mp hc y hsum)
  · intro i
    have := congrArg (cgPhi n).symm (ha' i)
    simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at this
    show (cgPhi n).symm (u i) ∈ lin c
    rw [← this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem cg_gram_eq {e c : Fin d → Mat ℝ n} {A : Mat ℝ d} (he : Orth e)
    (hce : ∀ j, c j = ∑ i, A i j • e i) : (of fun i j => ip (c i) (c j)) = Aᵀ * A := by
  have := cg_gram_change (innerProductBilinForm n) e c A hce
  simp only [innerProductBilinForm_apply] at this
  rw [this]
  have h1 : (of fun i j => ip (e i) (e j)) = 1 := by
    ext i j
    simp [he i j, Matrix.one_apply]
  rw [h1, mul_one]

theorem abs_matrixInner_le_sum (X Y : Mat ℝ n) : |ip X Y| ≤ ∑ i, ∑ j, |X j i| * |Y j i| := by
  unfold ip
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [_root_.abs_mul]

theorem abs_matrixInner_le_mul (X Y : Mat ℝ n) : |ip X Y| ≤ nm X * nm Y := by
  refine (abs_matrixInner_le_sum X Y).trans ?_
  calc ∑ i, ∑ j, |X j i| * |Y j i| ≤ ∑ i, ∑ j, |X j i| * nm Y := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have := norm_entry_le_matrixNorm₂ Y j i
        rw [Real.norm_eq_abs] at this
        exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = nm X * nm Y := by
        simp only [← Finset.sum_mul]
        congr 1
        simp only [nm, Real.norm_eq_abs]
        exact Finset.sum_comm

theorem abs_matrixInner_le_of_entry_le_one {X : Mat ℝ n} (hX : ∀ a b, |X a b| ≤ 1) (Y : Mat ℝ n) :
    |ip X Y| ≤ nm Y := by
  refine (abs_matrixInner_le_sum X Y).trans ?_
  calc ∑ i, ∑ j, |X j i| * |Y j i| ≤ ∑ i, ∑ j, |Y j i| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have := hX j i
        nlinarith [abs_nonneg (Y j i)]
    _ = nm Y := by
        simp only [nm, Real.norm_eq_abs]
        rw [Finset.sum_comm]

theorem cg_entry_le_one {X : Mat ℝ n} (hX : ip X X = 1) (a b : Fin n) : |X a b| ≤ 1 := by
  have h1 : X a b * X a b ≤ ∑ i, ∑ j, X j i * X j i := by
    have hin : X a b * X a b ≤ ∑ j, X j b * X j b :=
      Finset.single_le_sum (f := fun j => X j b * X j b) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ a)
    exact hin.trans (Finset.single_le_sum (f := fun i => ∑ j, X j i * X j i)
      (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ b))
  have h2 : ∑ i, ∑ j, X j i * X j i = 1 := by
    simpa [ip, Matrix.trace, Matrix.mul_apply] using hX
  rw [h2] at h1
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end CGramAux

theorem exists_orth {b : Fin d → Mat ℝ n} (h : LinearIndependent ℝ b) {k : Mat ℝ n}
    (hk : IsUnit k) : ∃ (e : Fin d → Mat ℝ n) (A : Mat ℝ d), Orth e ∧
      (∀ j, k * b j * k⁻¹ = ∑ i, A i j • e i) ∧ |A.det| = Real.exp (uu b k) ∧
      (∀ X, k * X * k⁻¹ ∈ lin e ↔ X ∈ lin b) ∧ (∀ s, IsUnit s → uu b (s * k) = uu b k + uu e s) ∧
      |(of fun i j => (b i * b j).trace).det|
        = Real.exp (2 * uu b k) * |(of fun i j => (e i * e j).trace).det| := by
  have hkd : IsUnit k.det := (Matrix.isUnit_iff_isUnit_det k).mp hk
  obtain ⟨e, A, he, hce, hA0, hel⟩ := cg_core (linearIndependent_matrix_conj hk h)
  have hce' : ∀ j, k * b j * k⁻¹ = ∑ i, A i j • e i := hce
  have hG : (of fun i j => ip (k * b i * k⁻¹) (k * b j * k⁻¹)) = Aᵀ * A := cg_gram_eq he hce'
  have huu : uu b k = Real.log |A.det| := by
    unfold uu
    rw [hG, Matrix.det_mul, Matrix.det_transpose, Real.log_mul hA0 hA0, Real.log_abs]
    ring
  refine ⟨e, A, he, hce', ?_, ?_, ?_, ?_⟩
  · rw [huu, Real.exp_log (abs_pos.mpr hA0)]
  · have h1 : lin e ≤ lin (fun j => k * b j * k⁻¹) :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hel)
    have h2 : lin (fun j => k * b j * k⁻¹) ≤ lin e :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => by
        simp only [SetLike.mem_coe]
        rw [hce' j]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    intro X
    constructor
    · intro hX
      have := cg_conj_mem k⁻¹ k (h1 hX)
      rw [cg_conj_cancel hkd] at this
      simpa only [cg_conj_cancel hkd] using this
    · intro hX
      exact h2 (cg_conj_mem k k⁻¹ hX)
  · intro s hs
    have hfli : LinearIndependent ℝ (fun i => s * e i * s⁻¹) := linearIndependent_matrix_conj hs (linearIndependent_of_matrix_orthonormal he)
    obtain ⟨e', B, he', hfe', hB0, -⟩ := cg_core hfli
    have hGf : (of fun i j => ip (s * e i * s⁻¹) (s * e j * s⁻¹)) = Bᵀ * B := cg_gram_eq he' hfe'
    have hsc : ∀ j, s * k * b j * (s * k)⁻¹ = ∑ i, A i j • (s * e i * s⁻¹) := by
      intro j
      rw [Matrix.mul_inv_rev]
      have : s * k * b j * (k⁻¹ * s⁻¹) = s * (k * b j * k⁻¹) * s⁻¹ := by simp only [mul_assoc]
      rw [this, hce' j, Finset.mul_sum, Finset.sum_mul]
      simp [Matrix.mul_smul, Matrix.smul_mul]
    have hG2 : (of fun i j => ip (s * k * b i * (s * k)⁻¹) (s * k * b j * (s * k)⁻¹)) =
        Aᵀ * (Bᵀ * B) * A := by
      rw [← hGf]
      have := cg_gram_change (innerProductBilinForm n) (fun i => s * e i * s⁻¹) _ A hsc
      simpa only [innerProductBilinForm_apply] using this
    rw [huu]
    unfold uu
    rw [hG2, hGf]
    simp only [Matrix.det_mul, Matrix.det_transpose]
    have hB2 : B.det * B.det ≠ 0 := mul_ne_zero hB0 hB0
    have hA2 : A.det * A.det ≠ 0 := mul_ne_zero hA0 hA0
    rw [show A.det * (B.det * B.det) * A.det = (A.det * A.det) * (B.det * B.det) by ring,
      Real.log_mul hA2 hB2, Real.log_mul hA0 hA0, Real.log_abs]
    ring
  · have hT : (of fun i j => (b i * b j).trace) = Aᵀ * (of fun i j => (e i * e j).trace) * A := by
      have := cg_gram_change (matrixTraceBilinForm n) e (fun j => k * b j * k⁻¹) A hce'
      simp only [matrixTraceBilinForm_apply] at this
      rw [← this]
      ext i j
      simp only [of_apply]
      have hmul : k * b i * k⁻¹ * (k * b j * k⁻¹) = k * (b i * b j) * k⁻¹ := by
        simp only [mul_assoc]
        rw [← mul_assoc k⁻¹ k, Matrix.nonsing_inv_mul k hkd, one_mul]
      rw [hmul, cg_trace_conj hkd]
    rw [hT, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, _root_.abs_mul, _root_.abs_mul,
      huu, two_mul, Real.exp_add, Real.exp_log (abs_pos.mpr hA0)]
    ring

theorem logGramDet_le_log_matrixNorm {b : Fin d → Mat ℝ (g + g)} (hg : 0 < g) (h : LinearIndependent ℝ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, IsSymplecticMatrix k → uu b k ≤ C * (1 + Real.log (nm k)) := by
  have hM1 : 1 ≤ ∑ i, nm (b i) + 1 := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => matrixNorm_nonneg₅ (b i))
    linarith
  have hbM : ∀ i, nm (b i) ≤ ∑ i, nm (b i) + 1 := fun i => by
    have := Finset.single_le_sum (f := fun i => nm (b i)) (fun i _ => matrixNorm_nonneg₅ (b i))
      (Finset.mem_univ i)
    linarith
  generalize ∑ i, nm (b i) + 1 = M at hM1 hbM
  have hM0 : 0 < M := by linarith
  have hlf : 0 ≤ Real.log (d.factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdlM : 0 ≤ (d : ℝ) * Real.log M := mul_nonneg hd hlM
  refine ⟨Real.log (d.factorial : ℝ) + 2 * d + d * Real.log M, by positivity, fun k hk => ?_⟩
  have hk1 : 1 ≤ nm k := hk.one_le_matrixNorm_of_isSymplectic hg
  have hk0 : 0 < nm k := by linarith
  have hkinv : nm k⁻¹ = nm k := hk.matrixNorm_inv_of_isSymplectic
  have hL : 0 ≤ Real.log (nm k) := Real.log_nonneg hk1
  have hc : ∀ i, nm (k * b i * k⁻¹) ≤ nm k ^ 2 * M := fun i => by
    calc nm (k * b i * k⁻¹) ≤ nm (k * b i) * nm k⁻¹ := matrixNorm_mul_le₄ _ _
      _ ≤ (nm k * nm (b i)) * nm k := by
          rw [hkinv]; exact mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) (matrixNorm_nonneg₅ _)
      _ ≤ nm k ^ 2 * M := by nlinarith [hbM i, matrixNorm_nonneg₅ (b i), matrixNorm_nonneg₅ k]
  have hentry : ∀ i j, |(of fun i j => ip (k * b i * k⁻¹) (k * b j * k⁻¹)) i j|
      ≤ nm k ^ 4 * M ^ 2 := by
    intro i j
    simp only [of_apply]
    calc |ip (k * b i * k⁻¹) (k * b j * k⁻¹)| ≤ nm (k * b i * k⁻¹) * nm (k * b j * k⁻¹) :=
          abs_matrixInner_le_mul _ _
      _ ≤ (nm k ^ 2 * M) * (nm k ^ 2 * M) :=
          mul_le_mul (hc i) (hc j) (matrixNorm_nonneg₅ _) (by positivity)
      _ = nm k ^ 4 * M ^ 2 := by ring
  have hdet : |(of fun i j => ip (k * b i * k⁻¹) (k * b j * k⁻¹)).det|
      ≤ (d.factorial : ℝ) * (nm k ^ 4 * M ^ 2) ^ d := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) hentry
    simpa [Fintype.card_fin, nsmul_eq_mul] using this
  unfold uu
  rcases eq_or_ne (of fun i j => ip (k * b i * k⁻¹) (k * b j * k⁻¹)).det 0 with h0 | h0
  · rw [h0, Real.log_zero, zero_div]
    exact mul_nonneg (by positivity) (by linarith)
  · have hpos : 0 < |(of fun i j => ip (k * b i * k⁻¹) (k * b j * k⁻¹)).det| := abs_pos.mpr h0
    have hf0 : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    have hx0 : nm k ^ 4 * M ^ 2 ≠ 0 := (mul_pos (pow_pos hk0 4) (pow_pos hM0 2)).ne'
    have hlog : Real.log (of fun i j => ip (k * b i * k⁻¹) (k * b j * k⁻¹)).det
        ≤ Real.log (d.factorial : ℝ) + d * (4 * Real.log (nm k) + 2 * Real.log M) := by
      rw [← Real.log_abs]
      calc Real.log |(of fun i j => ip (k * b i * k⁻¹) (k * b j * k⁻¹)).det|
          ≤ Real.log ((d.factorial : ℝ) * (nm k ^ 4 * M ^ 2) ^ d) := Real.log_le_log hpos hdet
        _ = _ := by
          rw [Real.log_mul hf0 (pow_ne_zero _ hx0), Real.log_pow, Real.log_mul (pow_ne_zero _ hk0.ne')
            (pow_ne_zero _ hM0.ne'), Real.log_pow, Real.log_pow]
          push_cast
          ring
    nlinarith [mul_nonneg hlf hL, mul_nonneg hdlM hL, mul_nonneg hd hL]

theorem volume_frame_ball (n d : ℕ) : ∃ C : ℝ, ∀ (b : Fin d → Mat ℝ n) (k : Mat ℝ n) (r : ℝ),
    LinearIndependent ℝ b → IsUnit k → 0 ≤ r →
    MeasureTheory.volume {y : Fin d → ℝ | nm (k * (∑ i, y i • b i) * k⁻¹) ≤ r}
      ≤ ENNReal.ofReal (C * r ^ d * Real.exp (-uu b k)) := by
  refine ⟨2 ^ d, fun b k r hb hk hr => ?_⟩
  obtain ⟨e, A, he, hce, hA, -, -, -⟩ := exists_orth hb hk
  have hA0 : A.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hA
    exact (Real.exp_pos _).ne' hA.symm
  have hsub : {y : Fin d → ℝ | nm (k * (∑ i, y i • b i) * k⁻¹) ≤ r} ⊆
      (Matrix.toLin' A) ⁻¹' Set.Icc (fun _ => -r) (fun _ => r) := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy
    have hZ : k * (∑ i, y i • b i) * k⁻¹ = ∑ j, (A *ᵥ y) j • e j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [Matrix.mul_smul, Matrix.smul_mul, hce, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp [Matrix.mulVec, dotProduct, mul_comm]
    have hco : ∀ j, |(A *ᵥ y) j| ≤ r := by
      intro j
      have h1 : (A *ᵥ y) j = ip (e j) (k * (∑ i, y i • b i) * k⁻¹) := by
        rw [hZ, matrixInner_sum_smul_of_orthonormal he]
      rw [h1]
      exact (abs_matrixInner_le_of_entry_le_one (cg_entry_le_one (by simpa using he j j)) _).trans hy
    simp only [Set.mem_preimage, Set.mem_Icc, Matrix.toLin'_apply]
    exact ⟨fun j => (abs_le.mp (hco j)).1, fun j => (abs_le.mp (hco j)).2⟩
  calc MeasureTheory.volume {y : Fin d → ℝ | nm (k * (∑ i, y i • b i) * k⁻¹) ≤ r}
      ≤ MeasureTheory.volume ((Matrix.toLin' A) ⁻¹' Set.Icc (fun _ : Fin d => -r) fun _ => r) :=
        MeasureTheory.measure_mono hsub
    _ = ENNReal.ofReal |(LinearMap.det (Matrix.toLin' A))⁻¹| *
          MeasureTheory.volume (Set.Icc (fun _ : Fin d => -r) fun _ => r) :=
        MeasureTheory.Measure.addHaar_preimage_linearMap (μ := MeasureTheory.volume)
          (by rwa [LinearMap.det_toLin']) _
    _ = ENNReal.ofReal (2 ^ d * r ^ d * Real.exp (-uu b k)) := by
        rw [LinearMap.det_toLin', Real.volume_Icc_pi]
        simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (abs_nonneg _)]
        congr 1
        rw [abs_inv, hA, Real.exp_neg, show r + r = 2 * r by ring, mul_pow]
        ring

end MumfordTateTateForms
