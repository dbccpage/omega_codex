import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.MatrixForm
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.ConeSum
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.LB
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem cumulativeExponent_eq_sum (c : ℕ) (a : Fin n → ℕ) : cumulativeExponent c a = ∑ i, a i • om n (i + 1) + cumulativeExponent c 0 := by
  funext j
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  simp only [cumulativeExponent, om, Pi.zero_apply, Finset.sum_sub_distrib,
    nsmul_eq_mul, Nat.lt_succ_iff, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun i : Fin n => (j : ℕ) ≤ i) = Finset.Ici j := by ext; simp
  rw [this]; simp; ring
theorem t_prod : ∀ (k : ℕ) (w : Fin k → Fin n → ℤ) (a : Fin k → ℕ),
    (List.ofFn fun i => tμ n v (w i) ^ a i).prod = tμ n v (∑ i, a i • w i)
  | 0, _, _ => by simp
  | k + 1, w, a => by
    rw [List.ofFn_succ, List.prod_cons, t_prod k, Fin.sum_univ_succ, tμ_add, tμ_nsmul]
def nxt (μ : Fin n → ℤ) (i : Fin n) : ℤ := if h : (i : ℕ) + 1 < n then μ ⟨i + 1, h⟩ else 0
theorem cumulative_succ (c : ℕ) (a : Fin n → ℕ) (j) : cumulativeExponent c a j = a j - c + nxt (cumulativeExponent c a) j := by
  rw [nxt, cumulativeExponent, ← Finset.Ioi_insert, Finset.sum_insert Finset.notMem_Ioi_self]
  split_ifs with h
  · rw [cumulativeExponent, show Finset.Ioi j = Finset.Ici ⟨j + 1, h⟩ from by ext; simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_def]; omega]
  · rw [Finset.sum_eq_zero]
    intro i hi
    have : (j : ℕ) < i := Fin.lt_def.1 (Finset.mem_Ioi.1 hi)
    omega
theorem exists_eq_cumulativeExponent (c : ℕ) (μ : Fin n → ℤ) (h : ∀ i, nxt μ i - c ≤ μ i) : ∃ a, μ = cumulativeExponent c a := by
  refine ⟨fun i => (μ i - nxt μ i + c).toNat, funext fun j => ?_⟩
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    rw [cumulative_succ]
    have := h j
    have e : nxt (cumulativeExponent c fun i => (μ i - nxt μ i + c).toNat) j = nxt μ j := by
      conv_lhs => rw [nxt]
      conv_rhs => rw [nxt]
      split_ifs with h
      · exact (ih _ (by simp [Fin.lt_def])).symm
      · rfl
    omega
theorem next_sub_le_of_succ_sub_le (μ : Fin n → ℤ) (c : ℕ) (h : ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j - c ≤ μ i)
    (h' : -c ≤ lastZ μ) (i) : nxt μ i - c ≤ μ i := by
  rw [nxt]; split_ifs with e
  · exact h _ _ rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨i, by omega⟩
    rw [LC.lastZ_eq_apply_last] at h'
    have : i = Fin.last m := Fin.ext (by simp; omega)
    rw [this]; omega
theorem a_le (c : ℕ) (a : Fin n → ℕ) (μ : Fin n → ℤ) (i) (h : (a i : ℤ) - c = μ i - nxt μ i ∨ a i = 0) :
    (a i : ℝ) ≤ (c + 2) * (1 + ∑ j, |(μ j : ℝ)|) := by
  have h1 : ∀ j, |(μ j : ℝ)| ≤ ∑ j, |(μ j : ℝ)| := fun j =>
    Finset.single_le_sum (f := fun j => |(μ j : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h0 := (abs_nonneg _).trans (h1 i)
  rcases h with h | h
  · have h2 : |(nxt μ i : ℝ)| ≤ ∑ j, |(μ j : ℝ)| := by
      rw [nxt]; split_ifs
      · exact h1 _
      · simpa using h0
    have h3 : (a i : ℝ) - c = μ i - nxt μ i := by exact_mod_cast h
    have := le_abs_self (μ i : ℝ)
    have := neg_le_abs (nxt μ i : ℝ)
    have := h1 i
    have : (0 : ℝ) ≤ c := by positivity
    nlinarith
  · rw [h, Nat.cast_zero]; positivity
theorem suppGL (x₀ : Fv F v) {m : ℕ} (hm : 0 < m) : ∃ c : ℕ, ∀ (φ : Fv F v → ℂ) (W : GL (Fin n) (Fv F v) → ℂ),
    φ x₀ ≠ 1 → (∀ u a, UniT u → W (u * a) = φ (supA u.val) * W a) →
    (∀ g, ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, W (g * j) = W g) → ∀ μ, W (tμ n v μ) ≠ 0 →
    ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j - c ≤ μ i := by
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt ‖x₀‖ (one_lt_residueCard₇ v)
  refine ⟨m + e, fun φ W h1 h2 h3 μ h0 i j hij => not_lt.1 fun hlt => ?_⟩
  have ne : i ≠ j := by rintro rfl; omega
  let u : GL (Fin n) (Fv F v) := ⟨transvection i j x₀, transvection i j (-x₀),
    by rw [transvection_mul_transvection_same _ _ ne]; simp, by rw [transvection_mul_transvection_same _ _ ne]; simp⟩
  have hu : UniT u := fun a b h => by
    have : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; have : (j : ℕ) ≤ i := h; omega
    simp [u, transvection, single, this]
  have hs : supA u.val = x₀ := by
    rw [superdiagonalSum_fin, Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp [u, transvection, hij, ne]
    · intro b _ hb
      rw [if_neg]; intro h; exact hb (Fin.ext (by omega))
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h
      · have : a ≠ b := by rintro rfl; omega
        simp [u, transvection, this, single, ha.symm]
      · rfl
    · simp
  have := t_conj (-μ) u
  rw [tμ_neg, inv_inv] at this
  have hp := residueCard_pos₃ v
  have hj : (tμ n v μ)⁻¹ * u * tμ n v μ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
    rw [mem_principalCongruenceSubgroupGL_pos hm, this]
    intro a b
    rw [norm_torusConj_sub_one, residueCard_inv_pow]
    by_cases h : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h
      have : ‖(u.val - 1) i j‖ ≤ qv v ^ (e : ℤ) := by simpa [u, transvection] using he.le
      refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
      rw [← zpow_add₀ hp.ne']
      exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by simp only [Pi.neg_apply]; push_cast at hlt; omega)
    · simp [u, transvection, single, h]; positivity
  have := h3 (tμ n v μ) _ hj
  rw [show tμ n v μ * ((tμ n v μ)⁻¹ * u * tμ n v μ) = u * tμ n v μ by group, h2 _ _ hu, hs] at this
  exact h1 (mul_right_cancel₀ h0 (by rw [this, one_mul]))
theorem whittaker_support_symplectic_torus (x₀ : Fv F v) (m : ℕ) : ∃ c : ℕ, ∀ (φ : Fv F v → ℂ) (W : Sp n (Fv F v) → ℂ),
    φ x₀ ≠ 1 → (∀ u ∈ unipotentRadicalSp (wtB n) _, ∀ a, W (u * a) = φ (genericCharacterArg 2⁻¹ u) * W a) →
    (∀ g, ∀ j ∈ Kvc n v m, W (g * j) = W g) → ∀ μ, W (mS (tμ n v μ)) ≠ 0 → -c ≤ lastZ μ := by
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt ‖2 * x₀‖ (one_lt_residueCard₇ v)
  refine ⟨m + e, fun φ W h1 h2 h3 μ h0 => not_lt.1 fun hlt => ?_⟩
  rcases n with _ | n
  · simp [lastZ] at hlt; omega
  rw [LC.lastZ_eq_apply_last] at hlt
  let b : Sym (n + 1) (Fv F v) := ⟨diagonal (Pi.single (Fin.last n) (2 * x₀)), isSymm_diagonal _⟩
  have hs : genericCharacterArg 2⁻¹ (nS b) = x₀ := by
    rw [genericCharacterArg_siegelUnipotent, eA_succ_eq_single_last]; simp [b, vecMul_diagonal]; ring
  have := s_conj (-μ) (nS b)
  rw [tμ_neg, siegelLevi_inv, inv_inv] at this
  have hp := residueCard_pos₃ v
  have hj : (mS (tμ _ v μ))⁻¹ * nS b * mS (tμ _ v μ) ∈ Kvc _ v m := by
    rw [mem_Kvc, this]
    intro a a'
    rw [norm_torusConj_sub_one, residueCard_inv_pow]
    rcases a with a | a <;> rcases a' with a' | a'
    · simp [siegelUnipotent_val, one_apply]; positivity
    · by_cases h : a = Fin.last n ∧ a' = Fin.last n
      · obtain ⟨rfl, rfl⟩ := h
        have : ‖((nS b).val - 1) (.inl (Fin.last n)) (.inr (Fin.last n))‖ ≤ qv v ^ (e : ℤ) := by
          simpa [b, siegelUnipotent_val] using he.le
        refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
        rw [← zpow_add₀ hp.ne']
        exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by simp [ws]; push_cast at hlt; omega)
      · have : b.1 a a' = 0 := by
          by_cases h' : a = a'
          · subst h'; simp [b, Pi.single_apply] at h ⊢; simp [h]
          · simp [b, h']
        simp [siegelUnipotent_val, this]; positivity
    · simp [siegelUnipotent_val]; positivity
    · simp [siegelUnipotent_val, one_apply]; positivity
  have := h3 (mS (tμ _ v μ)) _ hj
  rw [show ∀ t u : Sp (n + 1) (Fv F v), t * (t⁻¹ * u * t) = u * t from fun _ _ => by group,
    h2 _ (siegelUnipotent_mem_unipotentRadical_wtB b), hs] at this
  exact h1 (mul_right_cancel₀ h0 (by rw [this, one_mul]))
theorem bd (n D c : ℕ) {q : ℝ} (hq : 1 < q) (C Y : ℝ) : ∃ (K : ℝ) (E : ℕ), ∀ (y : Fin n → ℝ)
    (U : Fin n → Matrix (Fin D) (Fin D) ℂ) (l u : Fin D → ℂ), (∀ j, |y j| ≤ Y) → (∀ i j k, ‖U i j k‖ ≤ C) →
    (∀ j, ‖l j‖ ≤ C) → (∀ j, ‖u j‖ ≤ C) →
    (∀ i, ∀ e ∈ spectrum ℂ (U i), ‖e‖ ≤ q ^ ∑ j, y j * om n (i + 1) j) → ∀ (a : Fin n → ℕ) (S : ℝ), 1 ≤ S →
    (∀ i, (a i : ℝ) ≤ (c + 2) * S) → ‖l ⬝ᵥ (List.ofFn fun i => U i ^ a i).prod *ᵥ u‖ ≤
      K * q ^ (∑ j, y j * cumulativeExponent c a j) * S ^ E ∧ 0 ≤ K := by
  have hp : 0 < q := one_pos.trans hq
  obtain ⟨K, E, h⟩ := LocalFactorsTheory.matBound n D (max C (q ^ (n * Y))) (q ^ (-(n * Y))) (by positivity)
  let R := q ^ ∑ j, Y * |((cumulativeExponent (n := n) c 0 j : ℤ) : ℝ)|
  refine ⟨D * D * C ^ 2 * |K| * (1 + n * (c + 2)) ^ E * R, E, fun y U l u hy hU hl hu hs a S hS ha =>
    ⟨?_, by positivity⟩⟩
  have hB : ∀ i : Fin n, |∑ j, y j * om n (i + 1) j| ≤ n * Y := fun i => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ Y fun j _ => ?_).trans (by simp))
    simp only [om]; split_ifs
    · simpa using hy j
    · simpa using (abs_nonneg _).trans (hy j)
  have h1 := h U (fun i => q ^ ∑ j, y j * om n (i + 1) j) (fun i j k => (hU i j k).trans (le_max_left _ _))
    (fun i => ⟨Real.rpow_le_rpow_of_exponent_le hq.le (abs_le.1 (hB i)).1,
      (Real.rpow_le_rpow_of_exponent_le hq.le (abs_le.1 (hB i)).2).trans (le_max_right _ _)⟩)
    (fun i e he _ => hs i e he) a
  have h2 : ∏ i : Fin n, (q ^ ∑ j, y j * om n (i + 1) j) ^ a i ≤ q ^ (∑ j, y j * cumulativeExponent c a j) * R := by
    simp only [← Real.rpow_mul_natCast hp.le, R]
    rw [← Real.rpow_sum_of_pos hp, ← Real.rpow_add hp]
    refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, cumulativeExponent_eq_sum c a]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (neg_le_abs _).trans ((abs_mul (y j) ((cumulativeExponent (n := n) c 0 j : ℤ) : ℝ)).trans_le
      (mul_le_mul_of_nonneg_right (hy j) (abs_nonneg _)))
    have e : ∑ i : Fin n, y j * om n (i + 1) j * a i = y j * ((∑ i, a i • om n (i + 1) :) j : ℤ) := by
      simp only [Finset.sum_apply, Pi.smul_apply]; simp only [nsmul_eq_mul]; push_cast
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, Pi.add_apply]; push_cast; linarith
  have h3 : 1 + ∑ i, (a i : ℝ) ≤ (1 + n * (c + 2)) * S := by
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => ha i
    simp at this; linarith
  have h4 : ∀ j k, ‖(List.ofFn fun i => U i ^ a i).prod j k‖ ≤
      |K| * ((1 + n * (c + 2)) * S) ^ E * (q ^ (∑ j, y j * cumulativeExponent c a j) * R) := fun j k =>
    (h1 j k).trans (by gcongr; exact le_abs_self K)
  generalize (List.ofFn fun i => U i ^ a i).prod = A at h4
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (D • (C * (|K| * ((1 + n * (c + 2)) * S) ^ E * (q ^ (∑ j, y j * cumulativeExponent c a j) * R) * C))) fun j _ =>
    (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_).trans (by rw [Finset.card_fin]))).trans_eq ?_)
  · rw [norm_mul, norm_mul]
    have := (norm_nonneg _).trans (hl j)
    exact mul_le_mul (hl j) (mul_le_mul (h4 j k) (hu k) (norm_nonneg _) ((norm_nonneg _).trans (h4 j k)))
      (by positivity) this
  · simp only [Finset.card_fin, nsmul_eq_mul, mul_pow]; ring
end SymplecticTransfer.LB
