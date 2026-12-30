import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.GaussProperty
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.ResidueStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Leibniz

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {d : ℕ}

section OneVariableDerivationKernel

theorem subfield_coeff_mul_mem {F : Type*} [Field F] (S : Subfield F) {A B : Polynomial F}
    (hA : ∀ i, A.coeff i ∈ S) (hB : ∀ i, B.coeff i ∈ S) : ∀ i, (A * B).coeff i ∈ S := by
  intro i
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hA _) (hB _)

theorem subfield_coeff_sub_mem {F : Type*} [Field F] (S : Subfield F) {A B : Polynomial F}
    (hA : ∀ i, A.coeff i ∈ S) (hB : ∀ i, B.coeff i ∈ S) : ∀ i, (A - B).coeff i ∈ S := by
  intro i
  rw [Polynomial.coeff_sub]
  exact S.sub_mem (hA _) (hB _)

theorem subfield_coeff_C_mul_mem {F : Type*} [Field F] (S : Subfield F) {a : F} (ha : a ∈ S)
    {A : Polynomial F} (hA : ∀ i, A.coeff i ∈ S) : ∀ i, (Polynomial.C a * A).coeff i ∈ S := by
  intro i
  rw [Polynomial.coeff_C_mul]
  exact S.mul_mem ha (hA _)

theorem subfield_coeff_hasseDeriv_mem {F : Type*} [Field F] (S : Subfield F) {A : Polynomial F}
    (hA : ∀ i, A.coeff i ∈ S) (n : ℕ) : ∀ i, (Polynomial.hasseDeriv n A).coeff i ∈ S := by
  intro i
  rw [Polynomial.hasseDeriv_coeff]
  exact S.mul_mem (natCast_mem S _) (hA _)

theorem norm_eval_le_one_of_norm_coeff_le_one {F : Type*} [NormedField F] [IsUltrametricDist F] {t : F} (ht : ‖t‖ = 1)
    {A : Polynomial F} (hA : ∀ i, ‖A.coeff i‖ ≤ 1) : ‖A.eval t‖ ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_
  intro i _
  rw [norm_mul, norm_pow, ht, one_pow, mul_one]
  exact hA i

theorem norm_eval_lt_one_of_norm_coeff_lt_one {F : Type*} [NormedField F] [IsUltrametricDist F] {t : F} (ht : ‖t‖ = 1)
    {A : Polynomial F} (hA : ∀ i, ‖A.coeff i‖ < 1) : ‖A.eval t‖ < 1 := by
  rw [Polynomial.eval_eq_sum_range]
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (⟨0, by simp⟩ : (Finset.range (A.natDegree + 1)).Nonempty) (fun i => A.coeff i * t ^ i)
  refine lt_of_le_of_lt hi ?_
  rw [norm_mul, norm_pow, ht, one_pow, mul_one]
  exact hA i

end OneVariableDerivationKernel

theorem iterate_gaussCompletionPderiv_add (j : Fin (d + 1)) (n : ℕ) (a b : GaussCompletion K d) :
    (gaussCompletionPderiv K d j)^[n] (a + b) = (gaussCompletionPderiv K d j)^[n] a + (gaussCompletionPderiv K d j)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, gaussCompletionPderiv_add]

theorem gaussCompletionPderiv_zero (j : Fin (d + 1)) : gaussCompletionPderiv K d j 0 = 0 :=
  map_zero (completedPartialDerivation (K := K) j)

theorem iter_of_D_zero (j : Fin (d + 1)) (x : GaussCompletion K d) (h0 : gaussCompletionPderiv K d j x = 0)
    (n : ℕ) : (gaussCompletionPderiv K d j)^[n + 1] x = 0 := by
  rw [Function.iterate_succ_apply, h0]
  exact Function.iterate_fixed (gaussCompletionPderiv_zero j) n

theorem factorial_ne (n : ℕ) : ((n.factorial : ℕ) : GaussCompletion K d) ≠ 0 := by
  rw [← map_natCast (gaussCompletionConst K d)]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

theorem norm_factorial_pos (n : ℕ) : 0 < ‖((n.factorial : ℕ) : GaussCompletion K d)‖ :=
  norm_pos_iff.mpr (factorial_ne n)

theorem derivKernel_norm_choose (n k : ℕ) (hk : k ≤ n) :
    ‖((n.choose k : ℕ) : GaussCompletion K d)‖ * ‖((k.factorial : ℕ) : GaussCompletion K d)‖ *
      ‖(((n - k).factorial : ℕ) : GaussCompletion K d)‖ = ‖((n.factorial : ℕ) : GaussCompletion K d)‖ := by
  rw [← norm_mul, ← norm_mul, ← Nat.cast_mul, ← Nat.cast_mul,
    Nat.choose_mul_factorial_mul_factorial hk]

theorem norm_iterate_derivation_mul_sub_le_factorial (j : Fin (d + 1)) (x f q : GaussCompletion K d) (h0 : gaussCompletionPderiv K d j x = 0)
    (hq : ‖q‖ ≤ 1) (n : ℕ) :
    ‖(gaussCompletionPderiv K d j)^[n] (f * q) - f * (gaussCompletionPderiv K d j)^[n] q‖ ≤
      ‖((n.factorial : ℕ) : GaussCompletion K d)‖ * ‖f - x‖ := by
  rw [iterate_D_mul, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id,
    Nat.sub_zero, add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  intro k hk
  have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
  have hf : (gaussCompletionPderiv K d j)^[k + 1] f = (gaussCompletionPderiv K d j)^[k + 1] (f - x) := by
    have : f = x + (f - x) := by ring
    conv_lhs => rw [this]
    rw [iterate_gaussCompletionPderiv_add, iter_of_D_zero j x h0, zero_add]
  rw [hf, norm_mul, norm_mul]
  have h1 := norm_iterate_D_le j (k + 1) (f - x)
  have h2 := norm_iterate_D_le j (n - (k + 1)) q
  have h3 := derivKernel_norm_choose (K := K) (d := d) n (k + 1) hkn
  have hq' : ‖(gaussCompletionPderiv K d j)^[n - (k + 1)] q‖ ≤
      ‖(((n - (k + 1)).factorial : ℕ) : GaussCompletion K d)‖ :=
    le_trans h2 (mul_le_of_le_one_right (norm_nonneg _) hq)
  calc ‖((n.choose (k + 1) : ℕ) : GaussCompletion K d)‖ *
        (‖(gaussCompletionPderiv K d j)^[k + 1] (f - x)‖ * ‖(gaussCompletionPderiv K d j)^[n - (k + 1)] q‖)
      ≤ ‖((n.choose (k + 1) : ℕ) : GaussCompletion K d)‖ *
          ((‖(((k + 1).factorial : ℕ) : GaussCompletion K d)‖ * ‖f - x‖) *
            ‖(((n - (k + 1)).factorial : ℕ) : GaussCompletion K d)‖) := by
        gcongr
    _ = ‖((n.factorial : ℕ) : GaussCompletion K d)‖ * ‖f - x‖ := by
        rw [← h3]; ring

theorem norm_coeff_hasseDeriv_wronskian_lt_one (J : Set (Fin (d + 1))) (j : Fin (d + 1)) (hj : j ∈ J)
    (x f : GaussCompletion K d) (h0 : gaussCompletionPderiv K d j x = 0) (P Q : Polynomial (GaussCompletion K d))
    (hPE : ∀ i, P.coeff i ∈ omitVarsClosure K d J) (hQE : ∀ i, Q.coeff i ∈ omitVarsClosure K d J)
    (hqle : ‖Q.eval (gaussCompletionVar K d j)‖ ≤ 1)
    (hpf : P.eval (gaussCompletionVar K d j) = f * Q.eval (gaussCompletionVar K d j)) (hfx : ‖f - x‖ < 1)
    (n i : ℕ) :
    ‖(Q * Polynomial.hasseDeriv n P - P * Polynomial.hasseDeriv n Q).coeff i‖ < 1 := by
  set S := omitVarsClosureSubfield (K := K) (d := d) J with hS
  have hmem : ∀ y, y ∈ S ↔ y ∈ omitVarsClosure K d J := mem_ESub J
  have hPS : ∀ i, P.coeff i ∈ S := fun i => (hmem _).mpr (hPE i)
  have hQS : ∀ i, Q.coeff i ∈ S := fun i => (hmem _).mpr (hQE i)
  have hWS : ∀ i, (Q * Polynomial.hasseDeriv n P - P * Polynomial.hasseDeriv n Q).coeff i ∈ S :=
    subfield_coeff_sub_mem S (subfield_coeff_mul_mem S hQS (subfield_coeff_hasseDeriv_mem S hPS n))
      (subfield_coeff_mul_mem S hPS (subfield_coeff_hasseDeriv_mem S hQS n))
  refine lt_of_le_of_lt (gauss_E J j hj _ (fun i => (hmem _).mp (hWS i)) i) ?_
  have hDP := iterate_D_eval j P (fun i => gaussCompletionPderiv_eq_zero_of_mem_E J j hj _ (hPE i)) n
  have hDQ := iterate_D_eval j Q (fun i => gaussCompletionPderiv_eq_zero_of_mem_E J j hj _ (hQE i)) n
  have hB := norm_iterate_derivation_mul_sub_le_factorial j x f (Q.eval (gaussCompletionVar K d j)) h0 hqle n
  have hkey : ((n.factorial : ℕ) : GaussCompletion K d) *
      (Q * Polynomial.hasseDeriv n P - P * Polynomial.hasseDeriv n Q).eval (gaussCompletionVar K d j) =
      Q.eval (gaussCompletionVar K d j) * ((gaussCompletionPderiv K d j)^[n] (f * Q.eval (gaussCompletionVar K d j)) -
        f * (gaussCompletionPderiv K d j)^[n] (Q.eval (gaussCompletionVar K d j))) := by
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, ← hpf, hDP, hDQ, hpf]
    ring
  have hn := norm_factorial_pos (K := K) (d := d) n
  refine lt_of_mul_lt_mul_left ?_ hn.le
  rw [← norm_mul, hkey, norm_mul, mul_one]
  calc ‖Q.eval (gaussCompletionVar K d j)‖ * ‖(gaussCompletionPderiv K d j)^[n] (f * Q.eval (gaussCompletionVar K d j)) -
        f * (gaussCompletionPderiv K d j)^[n] (Q.eval (gaussCompletionVar K d j))‖
      ≤ 1 * (‖((n.factorial : ℕ) : GaussCompletion K d)‖ * ‖f - x‖) :=
        mul_le_mul hqle hB (norm_nonneg _) zero_le_one
    _ < ‖((n.factorial : ℕ) : GaussCompletion K d)‖ := by
        rw [one_mul]
        exact mul_lt_of_lt_one_right hn hfx

theorem exists_mem_omitVarsClosure_norm_sub_lt_one_of_approx (J : Set (Fin (d + 1))) (j : Fin (d + 1)) (hj : j ∈ J)
    (x : GaussCompletion K d) (h0 : gaussCompletionPderiv K d j x = 0) (hx1 : ‖x‖ ≤ 1)
    (P Q : Polynomial (GaussCompletion K d))
    (hPE : ∀ i, P.coeff i ∈ omitVarsClosure K d J) (hQE : ∀ i, Q.coeff i ∈ omitVarsClosure K d J)
    (hQle : ∀ i, ‖Q.coeff i‖ ≤ 1) (i0 : ℕ) (hQ1 : ‖Q.coeff i0‖ = 1)
    (hq0 : Q.eval (gaussCompletionVar K d j) ≠ 0)
    (hxf : ‖x - P.eval (gaussCompletionVar K d j) / Q.eval (gaussCompletionVar K d j)‖ < 1) :
    ∃ c ∈ omitVarsClosure K d J, ‖x - c‖ < 1 := by
  set S := omitVarsClosureSubfield (K := K) (d := d) J with hS
  have hmem : ∀ y, y ∈ S ↔ y ∈ omitVarsClosure K d J := mem_ESub J
  have hθ1 : ‖gaussCompletionVar K d j‖ = 1 := norm_gaussCompletionVar j
  obtain ⟨f, hf⟩ : ∃ f, f = P.eval (gaussCompletionVar K d j) / Q.eval (gaussCompletionVar K d j) := ⟨_, rfl⟩
  have hqle : ‖Q.eval (gaussCompletionVar K d j)‖ ≤ 1 := norm_eval_le_one_of_norm_coeff_le_one hθ1 hQle
  have hqge : 1 ≤ ‖Q.eval (gaussCompletionVar K d j)‖ := by
    have := gauss_E J j hj Q hQE i0
    rwa [hQ1] at this
  have hpf : P.eval (gaussCompletionVar K d j) = f * Q.eval (gaussCompletionVar K d j) := by
    rw [hf, div_mul_cancel₀ _ hq0]
  have hfx : ‖f - x‖ < 1 := by rw [norm_sub_rev, hf]; exact hxf
  have hf1 : ‖f‖ ≤ 1 := by
    have : f = x + (f - x) := by ring
    rw [this]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hx1 hfx.le)
  have hPle : ∀ i, ‖P.coeff i‖ ≤ 1 := fun i => le_trans (gauss_E J j hj P hPE i)
    (by rw [hpf, norm_mul]; exact mul_le_one₀ hf1 (norm_nonneg _) hqle)
  have hW := norm_coeff_hasseDeriv_wronskian_lt_one J j hj x f h0 P Q hPE hQE hqle hpf hfx
  obtain ⟨i, hQi, hsmall⟩ := residue_exists_norm_coeff_sub_C_mul_lt_one_of_hasseDeriv P Q hPle hQle ⟨i0, hQ1⟩ hW
  have hcE : P.coeff i / Q.coeff i ∈ omitVarsClosure K d J :=
    (hmem _).mp (S.div_mem ((hmem _).mpr (hPE i)) ((hmem _).mpr (hQE i)))
  generalize P.coeff i / Q.coeff i = c at hsmall hcE
  refine ⟨c, hcE, ?_⟩
  have hev : ‖P.eval (gaussCompletionVar K d j) - c * Q.eval (gaussCompletionVar K d j)‖ < 1 := by
    have h := norm_eval_lt_one_of_norm_coeff_lt_one hθ1 hsmall
    rwa [Polynomial.eval_sub, Polynomial.eval_C_mul] at h
  have hfc : ‖f - c‖ < 1 := by
    have e : f - c = (P.eval (gaussCompletionVar K d j) - c * Q.eval (gaussCompletionVar K d j)) /
        Q.eval (gaussCompletionVar K d j) := by
      rw [hf]; field_simp
    rw [e, norm_div]
    exact lt_of_le_of_lt (div_le_self (norm_nonneg _) hqge) hev
  have e2 : x - c = (x - f) + (f - c) := by ring
  rw [e2]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hfc)
  rw [norm_sub_rev]; exact hfx

theorem exists_mem_omitVarsClosure_norm_sub_lt_one (J : Set (Fin (d + 1))) (j : Fin (d + 1)) (hj : j ∈ J)
    (x : GaussCompletion K d) (hx : x ∈ omitVarsClosure K d (J \ {j})) (h0 : gaussCompletionPderiv K d j x = 0)
    (hx1 : ‖x‖ ≤ 1) : ∃ c ∈ omitVarsClosure K d J, ‖x - c‖ < 1 := by
  classical
  set S := omitVarsClosureSubfield (K := K) (d := d) J with hS
  have hmem : ∀ y, y ∈ S ↔ y ∈ omitVarsClosure K d J := mem_ESub J
  obtain ⟨P0, Q0, hP0, hQ0, hQZeroNe, hxf⟩ := dense_E J j hj x hx 1 one_pos
  have hQ0nz : Q0 ≠ 0 := by rintro rfl; exact hQZeroNe (by simp)
  obtain ⟨i0, hi0, hmax⟩ := Q0.support.exists_max_image (fun i => ‖Q0.coeff i‖)
    (Polynomial.nonempty_support_iff.mpr hQ0nz)
  have ha : Q0.coeff i0 ≠ 0 := Polynomial.mem_support_iff.mp hi0
  have hamax : ∀ i, ‖Q0.coeff i‖ ≤ ‖Q0.coeff i0‖ := by
    intro i
    by_cases hi : i ∈ Q0.support
    · exact hmax i hi
    · rw [Polynomial.notMem_support_iff.mp hi, norm_zero]; exact norm_nonneg _
  have haE : Q0.coeff i0 ∈ omitVarsClosure K d J := hQ0 i0
  generalize ha_def : Q0.coeff i0 = a at ha hamax haE
  have haS : a⁻¹ ∈ S := S.inv_mem ((hmem _).mpr haE)
  refine exists_mem_omitVarsClosure_norm_sub_lt_one_of_approx J j hj x h0 hx1 (Polynomial.C a⁻¹ * P0) (Polynomial.C a⁻¹ * Q0)
    (fun i => (hmem _).mp (subfield_coeff_C_mul_mem S haS (fun i => (hmem _).mpr (hP0 i)) i))
    (fun i => (hmem _).mp (subfield_coeff_C_mul_mem S haS (fun i => (hmem _).mpr (hQ0 i)) i))
    ?_ i0 ?_ ?_ ?_
  · intro i
    rw [Polynomial.coeff_C_mul, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr ha),
      mul_one]
    exact hamax i
  · rw [Polynomial.coeff_C_mul, ha_def, inv_mul_cancel₀ ha, norm_one]
  · rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (inv_ne_zero ha) hQZeroNe
  · rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      mul_div_mul_left _ _ (inv_ne_zero ha)]
    exact hxf

theorem exists_mem_omitVarsClosure_norm_sub_le_mul (J : Set (Fin (d + 1))) (j : Fin (d + 1)) (hj : j ∈ J) (r : ℝ)
    (hr : ∀ y : GaussCompletion K d, ‖y‖ < 1 → ‖y‖ ≤ r)
    (x : GaussCompletion K d) (hx : x ∈ omitVarsClosure K d (J \ {j})) (h0 : gaussCompletionPderiv K d j x = 0) :
    ∃ c ∈ omitVarsClosure K d J, ‖x - c‖ ≤ r * ‖x‖ := by
  by_cases hx0 : x = 0
  · refine ⟨0, ?_, ?_⟩
    · have := gaussCompletionConst_mem_E (K := K) (d := d) J 0
      rwa [map_zero] at this
    · rw [hx0, sub_zero, norm_zero, mul_zero]
  obtain ⟨a, ha, hxa⟩ := exists_const_norm_eq_of_ne_zero x hx0
  set SJ := omitVarsClosureSubfield (K := K) (d := d) (J \ {j})
  have hmemJ : ∀ y, y ∈ SJ ↔ y ∈ omitVarsClosure K d (J \ {j}) := mem_ESub (J \ {j})
  set y := gaussCompletionConst K d a⁻¹ * x with hy_def
  have hyE : y ∈ omitVarsClosure K d (J \ {j}) :=
    (hmemJ _).mp (SJ.mul_mem ((hmemJ _).mpr (gaussCompletionConst_mem_E _ _)) ((hmemJ _).mpr hx))
  have hy0 : gaussCompletionPderiv K d j y = 0 := by
    rw [hy_def, gaussCompletionPderiv_mul, h0, gaussCompletionPderiv_κ, mul_zero, mul_zero, add_zero]
  have hy1 : ‖y‖ = 1 := by
    rw [hy_def, norm_mul, norm_const_gaussCompletion, norm_inv, hxa, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  obtain ⟨c', hc'E, hc'⟩ := exists_mem_omitVarsClosure_norm_sub_lt_one J j hj y hyE hy0 hy1.le
  set S := omitVarsClosureSubfield (K := K) (d := d) J
  have hmem : ∀ y, y ∈ S ↔ y ∈ omitVarsClosure K d J := mem_ESub J
  refine ⟨gaussCompletionConst K d a * c', (hmem _).mp (S.mul_mem ((hmem _).mpr (gaussCompletionConst_mem_E _ _))
    ((hmem _).mpr hc'E)), ?_⟩
  have e : x - gaussCompletionConst K d a * c' = gaussCompletionConst K d a * (y - c') := by
    rw [hy_def, mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  rw [e, norm_mul, norm_const_gaussCompletion, ← hxa, mul_comm]
  exact mul_le_mul_of_nonneg_right (hr _ hc') (norm_nonneg _)

theorem mem_omitVarsClosure_of_pderiv_eq_zero (hK : isDiscretelyValuedNorm K) (J : Set (Fin (d + 1))) (j : Fin (d + 1)) (hj : j ∈ J)
    (x : GaussCompletion K d) (hx : x ∈ omitVarsClosure K d (J \ {j})) (h0 : gaussCompletionPderiv K d j x = 0) :
    x ∈ omitVarsClosure K d J := by
  obtain ⟨r, hr1, hr⟩ := isDiscretelyValuedNorm_HH0 (d := d) hK
  have hr0 : 0 ≤ r := by
    have := hr 0 (by rw [norm_zero]; exact zero_lt_one)
    rwa [norm_zero] at this
  set S := omitVarsClosureSubfield (K := K) (d := d) J
  have hmem : ∀ y, y ∈ S ↔ y ∈ omitVarsClosure K d J := mem_ESub J
  set SJ := omitVarsClosureSubfield (K := K) (d := d) (J \ {j})
  have hmemJ : ∀ y, y ∈ SJ ↔ y ∈ omitVarsClosure K d (J \ {j}) := mem_ESub (J \ {j})
  have hsub : omitVarsClosure K d J ⊆ omitVarsClosure K d (J \ {j}) := omitVarsClosure_anti Set.sdiff_subset
  have h00 : (0 : GaussCompletion K d) ∈ omitVarsClosure K d J := by
    have := gaussCompletionConst_mem_E (K := K) (d := d) J 0
    rwa [map_zero] at this
  have hiter : ∀ n : ℕ, ∃ c ∈ omitVarsClosure K d J, ‖x - c‖ ≤ r ^ n * ‖x‖ := by
    intro n
    induction n with
    | zero => exact ⟨0, h00, by simp⟩
    | succ n ih =>
      obtain ⟨c, hcE, hc⟩ := ih
      have hxc : x - c ∈ omitVarsClosure K d (J \ {j}) :=
        (hmemJ _).mp (SJ.sub_mem ((hmemJ _).mpr hx) ((hmemJ _).mpr (hsub hcE)))
      have hxc0 : gaussCompletionPderiv K d j (x - c) = 0 := by
        rw [← completedPartialDerivation_apply, map_sub, completedPartialDerivation_apply, completedPartialDerivation_apply, h0,
          gaussCompletionPderiv_eq_zero_of_mem_E J j hj c hcE, sub_zero]
      obtain ⟨c', hc'E, hc'⟩ := exists_mem_omitVarsClosure_norm_sub_le_mul J j hj r hr (x - c) hxc hxc0
      refine ⟨c + c', (hmem _).mp (S.add_mem ((hmem _).mpr hcE) ((hmem _).mpr hc'E)), ?_⟩
      rw [← sub_sub, pow_succ]
      calc ‖x - c - c'‖ ≤ r * ‖x - c‖ := hc'
        _ ≤ r * (r ^ n * ‖x‖) := mul_le_mul_of_nonneg_left hc hr0
        _ = r ^ n * r * ‖x‖ := by ring
  have hcl : x ∈ closure (omitVarsClosure K d J) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx1 : (0 : ℝ) < ‖x‖ + 1 := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hx1) hr1
    obtain ⟨c, hcE, hc⟩ := hiter n
    refine ⟨c, hcE, ?_⟩
    rw [dist_eq_norm]
    calc ‖x - c‖ ≤ r ^ n * ‖x‖ := hc
      _ ≤ r ^ n * (‖x‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0 n)
      _ < ε / (‖x‖ + 1) * (‖x‖ + 1) := mul_lt_mul_of_pos_right hn hx1
      _ = ε := div_mul_cancel₀ _ hx1.ne'
  rwa [(omitVarsClosure_isClosed J).closure_eq] at hcl

end
