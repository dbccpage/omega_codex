import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

open MeasureTheory in
theorem minkowski_linear_forms_exists_point (A : Mat ℝ n) (hA : |A.det| = 1) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hvol : 1 < ∏ i, r i) : ∃ l : Fin n → ℤ, l ≠ 0 ∧ ∀ i, |(A *ᵥ zr l) i| < r i := by
  classical
  set b0 := Pi.basisFun ℝ (Fin n) with hb0
  set s : Set (Fin n → ℝ) :=
    (Matrix.toLin' A) ⁻¹' (Set.univ.pi fun i => Set.Ioo (-r i) (r i)) with hsdef
  have hdet : LinearMap.det (Matrix.toLin' A) ≠ 0 := by
    rw [LinearMap.det_toLin']; intro h; rw [h, abs_zero] at hA; exact zero_ne_one hA
  have hs : volume s = ENNReal.ofReal (2 ^ n * ∏ i, r i) := by
    rw [hsdef, Measure.addHaar_preimage_linearMap volume hdet, LinearMap.det_toLin', abs_inv, hA,
      inv_one, ENNReal.ofReal_one, one_mul, Real.volume_pi_Ioo,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hr i])]
    congr 1
    rw [Finset.prod_congr rfl (fun i _ => (by ring : r i - -r i = 2 * r i)),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hF : volume (ZSpan.fundamentalDomain b0) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun]
    rw [Real.volume_pi_Ico (a := fun _ => (0:ℝ)) (b := fun _ => (1:ℝ))]
    simp
  have : Countable (Submodule.span ℤ (Set.range b0)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b0)); infer_instance
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [hsdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_pi, Set.mem_univ,
      Set.mem_Ioo, true_implies, Matrix.mulVec_neg, Pi.neg_apply] at hx ⊢
    intro i; constructor <;> linarith [(hx i).1, (hx i).2]
  have hconv : Convex ℝ s :=
    (convex_pi (fun i _ => convex_Ioo (-r i) (r i))).linear_preimage _
  have hlt : volume (ZSpan.fundamentalDomain b0) * 2 ^ Module.finrank ℝ (Fin n → ℝ) < volume s := by
    rw [hF, one_mul, Module.finrank_fin_fun, hs,
      show (2 : ENNReal) ^ n = ENNReal.ofReal (2 ^ n) by simp [ENNReal.ofReal_pow],
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact lt_mul_of_one_lt_right (by positivity) hvol
  obtain ⟨⟨x, hxL⟩, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b0 volume) hsymm hconv hlt
  have hxL' : x ∈ Submodule.span ℤ (Set.range b0) := hxL
  have hmem := (b0.mem_span_iff_repr_mem ℤ x).1 hxL'
  choose l hl using hmem
  have hzl : zr l = x := by
    funext i
    have := hl i
    simp only [hb0, Pi.basisFun_repr, algebraMap_int_eq, eq_intCast] at this
    simpa [zr] using this
  refine ⟨l, ?_, ?_⟩
  · rintro rfl
    apply hx0
    apply Subtype.ext
    simp only [AddSubgroup.coe_zero]
    rw [← hzl]; funext i; simp [zr]
  · intro i
    have hxs' : x ∈ s := hxs
    simp only [hsdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_pi, Set.mem_univ,
      Set.mem_Ioo, true_implies] at hxs'
    rw [hzl, abs_lt]; exact hxs' i

theorem minkowski_one_updateRow_mulVec_apply (a : Fin n) (c x : Fin n → ℝ) (i : Fin n) :
    ((1 : Mat ℝ n).updateRow a c *ᵥ x) i = if i = a then c ⬝ᵥ x else x i := by
  by_cases h : i = a
  · subst h; simp [Matrix.mulVec, Matrix.updateRow_self]
  · simp [Matrix.mulVec, Matrix.updateRow_ne h, h, dotProduct, Matrix.one_apply]

theorem minkowski_det_one_updateRow (a : Fin n) (c : Fin n → ℝ) :
    ((1 : Mat ℝ n).updateRow a c).det = c a := by
  have : (1 : Mat ℝ n).updateRow a c = (1 : Mat ℝ n).updateRow a (∑ k, c k • (1 : Mat ℝ n) k) := by
    congr 1; funext j; simp [Finset.sum_apply, Matrix.one_apply]
  rw [this, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]

theorem minkowski_exists_short_vector_notMem (k : Mat ℝ n) (y : ℝ) (hk : |k.det| = 1) (hy : 1 ≤ y)
    (hl : ∀ l : Fin n → ℤ, l ≠ 0 → 1 ≤ y * ‖k *ᵥ zr l‖)
    (W : Submodule ℝ (Fin n → ℝ)) (hW : W < ⊤) :
    ∃ l : Fin n → ℤ, k *ᵥ zr l ∉ W ∧ ‖k *ᵥ zr l‖ ≤ ((n : ℝ) * y) ^ n + 2 := by
  classical
  obtain ⟨f, hf0, hfW⟩ := W.exists_le_ker_of_lt_top hW
  set ψ : Fin n → ℝ := fun i => f (fun j => if i = j then 1 else 0) with hψdef
  have hfx : ∀ x, f x = ψ ⬝ᵥ x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp [dotProduct, hψdef, mul_comm]
  have hψ : ψ ≠ 0 := by
    intro h; apply hf0; refine LinearMap.ext fun x => ?_; rw [hfx, h]; simp
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    apply hψ; funext i; exact absurd ⟨i, Finset.mem_univ i⟩ h
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun i => |ψ i|) hne
  have hψa : ψ a ≠ 0 := by
    intro h; apply hψ; funext i
    have := ha i (Finset.mem_univ i); rw [h, abs_zero] at this
    simpa using le_antisymm this (abs_nonneg _)
  have hn1 : 1 ≤ n := by have := a.pos; omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hy0 : 0 < y := by linarith
  have hny : 1 ≤ (n : ℝ) * y := by nlinarith
  set c : Fin n → ℝ := fun i => ψ i / ψ a with hcdef
  have hca : c a = 1 := by simp [hcdef, hψa]
  have hcle : ∀ i, |c i| ≤ 1 := by
    intro i; simp only [hcdef, abs_div]
    rw [div_le_one (abs_pos.2 hψa)]; exact ha i (Finset.mem_univ i)
  have hcW : ∀ x ∈ W, c ⬝ᵥ x = 0 := by
    intro x hx
    have h1 : f x = 0 := hfW hx
    rw [hfx] at h1
    have : c ⬝ᵥ x = (ψ ⬝ᵥ x) / ψ a := by
      simp only [hcdef, dotProduct, Finset.sum_div]; congr 1; funext i; ring
    rw [this, h1, zero_div]
  set ε : ℝ := 1 / ((n : ℝ) * y) with hεdef
  have hε0 : 0 < ε := by positivity
  have hεy : ε ≤ 1 / y := by
    rw [hεdef]; apply one_div_le_one_div_of_le hy0; nlinarith
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact (div_le_one (by linarith)).2 hny
  set T : ℝ := ((n : ℝ) * y) ^ (n - 1) + 1 with hTdef
  have hT0 : 0 < T := by positivity
  set r : Fin n → ℝ := fun i => if i = a then T else ε with hrdef
  have hr : ∀ i, 0 < r i := by intro i; simp only [hrdef]; split_ifs <;> assumption
  have hcard : (Finset.univ.erase a).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have hprod : 1 < ∏ i, r i := by
    rw [← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ a)]
    rw [Finset.prod_congr rfl (fun i hi => (if_neg (Finset.ne_of_mem_erase hi) : r i = ε)),
      Finset.prod_const, hcard]
    have hra : r a = T := if_pos rfl
    rw [hra, hTdef, add_mul, hεdef, ← mul_pow, mul_one_div_cancel (by positivity), one_pow]
    have : 0 < (1 / ((n : ℝ) * y)) ^ (n - 1) := by positivity
    linarith
  set P : Mat ℝ n := (1 : Mat ℝ n).updateRow a c with hPdef
  have hdetP : P.det = 1 := by rw [hPdef, minkowski_det_one_updateRow, hca]
  obtain ⟨l, hl0, hlr⟩ := minkowski_linear_forms_exists_point (P * k) (by rw [Matrix.det_mul, hdetP, one_mul, hk]) r hr hprod
  set x := k *ᵥ zr l with hxdef
  have hx : ∀ i, |(P *ᵥ x) i| < r i := by
    intro i; have := hlr i; rwa [← Matrix.mulVec_mulVec] at this
  have hxi : ∀ i, i ≠ a → |x i| < ε := by
    intro i hi; have := hx i
    rw [hPdef, minkowski_one_updateRow_mulVec_apply, if_neg hi] at this; simpa [hrdef, hi] using this
  have hcx : |c ⬝ᵥ x| < T := by
    have := hx a
    rw [hPdef, minkowski_one_updateRow_mulVec_apply, if_pos rfl] at this; simpa [hrdef] using this
  have hsplit : c ⬝ᵥ x = x a + ∑ i ∈ Finset.univ.erase a, c i * x i := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), hca, one_mul]
  have hrest : |∑ i ∈ Finset.univ.erase a, c i * x i| ≤ ((n - 1 : ℕ) : ℝ) * ε := by
    calc |∑ i ∈ Finset.univ.erase a, c i * x i|
        ≤ ∑ i ∈ Finset.univ.erase a, |c i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ.erase a, ε := by
          apply Finset.sum_le_sum; intro i hi
          rw [abs_mul]
          have h1 := hcle i
          have h2 := hxi i (Finset.ne_of_mem_erase hi)
          calc |c i| * |x i| ≤ 1 * |x i| := by gcongr
            _ ≤ ε := by linarith
      _ = ((n - 1 : ℕ) : ℝ) * ε := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hmε : ((n - 1 : ℕ) : ℝ) * ε < 1 / y := by
    rw [hm, hεdef]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) hy0]
    nlinarith
  refine ⟨l, ?_, ?_⟩
  · intro hxW
    have h0 := hcW x hxW
    have hxa : |x a| < 1 / y := by
      have : x a = - ∑ i ∈ Finset.univ.erase a, c i * x i := by linarith
      rw [this, abs_neg]; linarith
    have hnorm : ‖x‖ < 1 / y := by
      rw [pi_norm_lt_iff (by positivity)]
      intro i
      rw [Real.norm_eq_abs]
      by_cases hi : i = a
      · rw [hi]; exact hxa
      · exact lt_of_lt_of_le (hxi i hi) hεy
    have := hl l hl0
    rw [← hxdef] at this
    have : y * ‖x‖ < 1 := by
      calc y * ‖x‖ < y * (1 / y) := by gcongr
        _ = 1 := by field_simp
    linarith
  · have hpow : ((n : ℝ) * y) ^ (n - 1) ≤ ((n : ℝ) * y) ^ n :=
      pow_le_pow_right₀ hny (Nat.sub_le n 1)
    have hm1 : ((n - 1 : ℕ) : ℝ) * ε ≤ 1 := by
      have : 1 / y ≤ 1 := by rw [div_le_one hy0]; exact hy
      linarith
    rw [← hxdef, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    by_cases hi : i = a
    · rw [hi]
      have : x a = c ⬝ᵥ x - ∑ j ∈ Finset.univ.erase a, c j * x j := by linarith
      rw [this]
      calc |c ⬝ᵥ x - ∑ j ∈ Finset.univ.erase a, c j * x j|
          ≤ |c ⬝ᵥ x| + |∑ j ∈ Finset.univ.erase a, c j * x j| := abs_sub _ _
        _ ≤ ((n : ℝ) * y) ^ n + 2 := by linarith
    · have := hxi i hi
      have : (0:ℝ) ≤ ((n : ℝ) * y) ^ n := by positivity
      linarith

theorem exists_short_frame (n : ℕ) : ∃ C : ℝ, ∀ (k : Mat ℝ n) (y : ℝ), |k.det| = 1 → 1 ≤ y →
    (∀ l : Fin n → ℤ, l ≠ 0 → 1 ≤ y * ‖k *ᵥ zr l‖) →
    ∃ v : Mat ℤ n, v.det ≠ 0 ∧ nm (k * v.map (↑)) ≤ C * y ^ n := by
  classical
  refine ⟨(n : ℝ) * n * ((n : ℝ) ^ n + 2), fun k y hk hy hl => ?_⟩
  set B : ℝ := ((n : ℝ) * y) ^ n + 2 with hBdef
  set S : Set (Fin n → ℝ) := (fun l => k *ᵥ zr l) '' {l | ‖k *ᵥ zr l‖ ≤ B} with hSdef
  have hS : Submodule.span ℝ S = ⊤ := by
    by_contra hne
    obtain ⟨l, hlW, hlB⟩ := minkowski_exists_short_vector_notMem k y hk hy hl (Submodule.span ℝ S) (lt_top_iff_ne_top.2 hne)
    exact hlW (Submodule.subset_span ⟨l, hlB, rfl⟩)
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℝ S
  let bas : Module.Basis b ℝ (Fin n → ℝ) := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hS])
  haveI : Finite b := Module.Finite.finite_basis bas
  haveI : Fintype b := Fintype.ofFinite b
  have hcardb : Fintype.card b = n := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fin_fun]
  let e : b ≃ Fin n := Fintype.equivFinOfCardEq hcardb
  have hmemS : ∀ j : Fin n, ∃ l : Fin n → ℤ, ‖k *ᵥ zr l‖ ≤ B ∧
      k *ᵥ zr l = ((e.symm j : b) : Fin n → ℝ) := by
    intro j
    obtain ⟨l, hlB, hleq⟩ := hbS (e.symm j).2
    exact ⟨l, hlB, hleq⟩
  choose L hLB hLeq using hmemS
  let v : Mat ℤ n := Matrix.of fun i j => L j i
  have hcol : ∀ i j, (k * v.map ((↑) : ℤ → ℝ)) i j = (k *ᵥ zr (L j)) i := by
    intro i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v, zr]
  refine ⟨v, ?_, ?_⟩
  · have hli : LinearIndependent ℝ (k * v.map ((↑) : ℤ → ℝ)).col := by
      have : (k * v.map ((↑) : ℤ → ℝ)).col = (Subtype.val : b → (Fin n → ℝ)) ∘ e.symm := by
        funext j i
        simp only [Matrix.col, Matrix.transpose_apply, Function.comp_apply]
        rw [hcol, hLeq]
      rw [this]
      exact hbli.comp _ e.symm.injective
    have hu := Matrix.linearIndependent_cols_iff_isUnit.1 hli
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hu
    have hd : (v.map ((↑) : ℤ → ℝ)).det ≠ 0 := fun h => by
      rw [h, mul_zero] at hu; exact not_isUnit_zero hu
    intro h0
    apply hd
    have := (Int.castRingHom ℝ).map_det v
    rw [h0, map_zero] at this
    rw [this]; rfl
  · have hentry : ∀ i j, ‖(k * v.map ((↑) : ℤ → ℝ)) i j‖ ≤ B := by
      intro i j
      rw [hcol]
      exact le_trans (norm_le_pi_norm _ i) (hLB j)
    calc nm (k * v.map ((↑) : ℤ → ℝ)) = ∑ i, ∑ j, ‖(k * v.map ((↑) : ℤ → ℝ)) i j‖ := rfl
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, B := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _; exact hentry i j
      _ = (n : ℝ) * n * B := by simp [Finset.sum_const, Finset.card_univ]; ring
      _ ≤ (n : ℝ) * n * ((n : ℝ) ^ n + 2) * y ^ n := by
          have h1 : (1 : ℝ) ≤ y ^ n := one_le_pow₀ hy
          rw [hBdef, mul_pow, mul_assoc ((n : ℝ) * n)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) n]

end MumfordTateTateForms
