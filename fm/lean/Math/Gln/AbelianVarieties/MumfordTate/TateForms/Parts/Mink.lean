import Mathlib

open Matrix MeasureTheory
namespace MumfordTateTateForms.G

theorem genmink_box {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (c : ℝ) (hc : 0 < c) (hcA : c ^ n = |A.det|) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ ∀ i, |(A *ᵥ fun j => (x j : ℝ)) i| ≤ c := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nontrivial (Fin n → ℝ) := inferInstance
  let b := Pi.basisFun ℝ (Fin n)
  have fund := ZSpan.isAddFundamentalDomain' b (volume : Measure (Fin n → ℝ))
  haveI : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  let f := Matrix.toLin' A⁻¹
  let s := f '' Set.Icc (fun _ => -c) (fun _ => c)
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨-y, ?_, by simp⟩
    constructor <;> intro i
    · have := hy.2 i; simp only [Pi.neg_apply]; linarith
    · have := hy.1 i; simp only [Pi.neg_apply]; linarith
  have hconv : Convex ℝ s := (convex_Icc _ _).linear_image f
  have hcpt : IsCompact s := isCompact_Icc.image f.continuous_of_finiteDimensional
  have hdetinv : |A⁻¹.det| = |A.det|⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv]
  have key : |A.det|⁻¹ * (2 * c) ^ n = 2 ^ n := by
    rw [mul_pow, hcA]; field_simp
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]; simp
  have hs : volume s = 2 ^ n := by
    rw [Measure.addHaar_image_linearMap, Real.volume_Icc_pi, LinearMap.det_toLin', hdetinv]
    simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)),
      show c + c = 2 * c by ring, key, ENNReal.ofReal_pow (by norm_num)]
    simp
  obtain ⟨x, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure fund
    hsymm hconv hcpt (by rw [hF, hs, Module.finrank_fin_fun, one_mul])
  have hmem : ((x : (Fin n → ℝ))) ∈ Submodule.span ℤ (Set.range b) := x.2
  rw [Module.Basis.mem_span_iff_repr_mem] at hmem
  choose z hz using hmem
  have hxz : (fun j => (z j : ℝ)) = (x : Fin n → ℝ) := by
    funext j; have := hz j; simpa [b] using this
  refine ⟨z, ?_, ?_⟩
  · intro hz0
    apply hx0
    ext1
    rw [← hxz, hz0]; funext j; simp
  · obtain ⟨y, hy, hyx⟩ := hxs
    have hAy : A *ᵥ (x : Fin n → ℝ) = y := by
      rw [← hyx]
      simp only [f, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
    intro i
    rw [hxz, hAy, abs_le]
    exact ⟨hy.1 i, hy.2 i⟩

theorem genmink_sum {n : ℕ} (v : Fin n → ℝ) (c : ℝ) (h : ∀ i, |v i| ≤ c) :
    ∑ i, v i ^ 2 ≤ n * c ^ 2 := by
  calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin n, c ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = n * c ^ 2 := by simp

theorem mink {n : ℕ} (hn : 0 < n) (g : Matrix (Fin n) (Fin n) ℝ) (hg : g.det ≠ 0)
    (h : ∀ x : Fin n → ℤ, x ≠ 0 → 1 ≤ ∑ i, (g *ᵥ fun j => (x j : ℝ)) i ^ 2) :
    ∃ u : Fin n → ℤ, u ≠ 0 ∧ ∀ x : Fin n → ℝ, (∑ j, u j * x j) ^ 2 ≤ n ^ 2 * ∑ i, (g *ᵥ x) i ^ 2 := by
  have hd : 0 < |g.det| := abs_pos.mpr hg
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set c := |g.det| ^ ((1 : ℝ) / n) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hd _
  have hcn : c ^ n = |g.det| := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hd.le, one_div_mul_cancel hnR.ne', Real.rpow_one]
  obtain ⟨x, hx0, hx⟩ := genmink_box hn g hg c hc0 hcn
  have h1 : 1 ≤ n * c ^ 2 := (h x hx0).trans (genmink_sum _ c hx)
  have hgu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  have hB : ((g⁻¹)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hg
  have hBc : c⁻¹ ^ n = |((g⁻¹)ᵀ).det| := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, inv_pow, hcn]
  obtain ⟨u, hu0, hu⟩ := genmink_box hn _ hB c⁻¹ (inv_pos.mpr hc0) hBc
  refine ⟨u, hu0, fun y => ?_⟩
  set v := (g⁻¹)ᵀ *ᵥ fun j => (u j : ℝ) with hv
  have hvs : ∑ i, v i ^ 2 ≤ n * n := by
    refine (genmink_sum v _ hu).trans ?_
    have hc2 : 0 < c ^ 2 := by positivity
    have : c⁻¹ ^ 2 ≤ n := by
      rw [inv_pow, inv_eq_one_div, div_le_iff₀ hc2]; linarith
    exact mul_le_mul_of_nonneg_left this hnR.le
  have hid : ∑ j, (u j : ℝ) * y j = ∑ i, v i * (g *ᵥ y) i := by
    have : v ⬝ᵥ (g *ᵥ y) = (fun j => (u j : ℝ)) ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec, hv, Matrix.mulVec_transpose, Matrix.vecMul_vecMul,
        Matrix.nonsing_inv_mul g hgu, Matrix.vecMul_one]
    exact this.symm
  rw [hid]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have hnn : 0 ≤ ∑ i, (g *ᵥ y) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc (∑ i, v i ^ 2) * ∑ i, (g *ᵥ y) i ^ 2 ≤ (n * n) * ∑ i, (g *ᵥ y) i ^ 2 :=
        mul_le_mul_of_nonneg_right hvs hnn
    _ = (n : ℝ) ^ 2 * ∑ i, (g *ᵥ y) i ^ 2 := by ring

open scoped MatrixOrder in
theorem parts_lemma101 {n : ℕ} (hn : 0 < n) (Q : QuadraticForm ℝ (Fin n → ℝ)) (hQ : Q.PosDef)
    (h : ∀ x : Fin n → ℤ, x ≠ 0 → 1 ≤ Q fun j => x j) :
    ∃ u : Fin n → ℤ, u ≠ 0 ∧ ∀ x : Fin n → ℝ, (∑ j, u j * x j) ^ 2 ≤ n ^ 2 * Q x := by
  set M := Q.toMatrix' with hMdef
  have hM : M.PosDef := QuadraticForm.posDef_toMatrix' hQ
  have hQx : ∀ x, Q x = x ⬝ᵥ M *ᵥ x := by
    intro x
    rw [hMdef, QuadraticForm.toMatrix', ← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
    exact (QuadraticMap.associated_eq_self_apply ℝ Q x).symm
  set g := CFC.sqrt M with hgdef
  have hM0 : 0 ≤ M := hM.posSemidef.nonneg
  have hgg : g * g = M := CFC.sqrt_mul_sqrt_self M hM0
  have hgs : gᵀ = g := by
    have := (CFC.sqrt_nonneg M).posSemidef.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hQg : ∀ x, Q x = ∑ i, (g *ᵥ x) i ^ 2 := by
    intro x
    rw [hQx, ← hgg, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    nth_rewrite 1 [← hgs]
    rw [Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  have hdet : g.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hgg
    rw [Matrix.det_mul, h0, zero_mul] at this
    exact hM.det_pos.ne this
  obtain ⟨u, hu0, hu⟩ := mink hn g hdet (fun x hx => (hQg _) ▸ h x hx)
  exact ⟨u, hu0, fun x => (hQg x).symm ▸ hu x⟩

end MumfordTateTateForms.G
