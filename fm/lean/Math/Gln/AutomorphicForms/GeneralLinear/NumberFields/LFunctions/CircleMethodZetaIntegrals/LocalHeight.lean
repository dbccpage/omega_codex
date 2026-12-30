import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E]

namespace AdelicMatrixHeights
variable {K : Type} [NormedField K] {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem term_le {A : Matrix ι ι K} {u w : ι → ℝ} (h : ∀ i j, ‖A i j‖ ≤ u i * w j) (σ : Equiv.Perm ι) :
    ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ (∏ i, u i) * ∏ i, w i := by
  have : ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ = ‖∏ i, A (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  rw [this, norm_prod, ← Equiv.prod_comp σ u, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _

theorem det_le {A : Matrix ι ι K} {u w : ι → ℝ} (h : ∀ i j, ‖A i j‖ ≤ u i * w j) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * ((∏ i, u i) * ∏ i, w i) := by
  rw [det_apply]
  refine (norm_sum_le_of_le _ fun σ _ => term_le h σ).trans ?_
  simp [Fintype.card_perm]

theorem det_le' [IsUltrametricDist K] {A : Matrix ι ι K} {u w : ι → ℝ} (h : ∀ i j, ‖A i j‖ ≤ u i * w j) :
    ‖A.det‖ ≤ (∏ i, u i) * ∏ i, w i := by
  rw [det_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (term_le h 1)) fun σ _ => term_le h σ

theorem le_htAt (ξ : Matrix (Fin r) (Fin r) K) {A : Matrix (Fin r) (Fin r) K} (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖(ξ + A).det‖ ≤ htAt ξ := by
  refine le_csSup ⟨?_, ?_⟩ ⟨A, h, rfl⟩
  swap
  · rintro _ ⟨A, h, rfl⟩
    refine det_le (A := ξ + A) (u := fun i => ‖ξ i‖ + 1) (w := 1) fun i j => ?_
    simpa using (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm (ξ i) j) (h i j))

theorem htAt_le {ξ : Matrix (Fin r) (Fin r) K} {b : ℝ} (h : ∀ A : Matrix (Fin r) (Fin r) K, (∀ i j, ‖A i j‖ ≤ 1) → ‖(ξ + A).det‖ ≤ b) : htAt ξ ≤ b :=
  csSup_le ⟨_, 0, by simp, rfl⟩ (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem htAt_nonneg (ξ : Matrix (Fin r) (Fin r) K) : 0 ≤ htAt ξ := (norm_nonneg _).trans (le_htAt ξ (A := 0) (by simp))

theorem add_updateRow (ξ A : Matrix ι ι K) (i : ι) (u : ι → K) : ξ + A.updateRow i u = (ξ + A).updateRow i (ξ i + u) := by
  ext k l
  by_cases e : k = i <;> simp [updateRow_apply, e]

theorem stretch (ξ : Matrix (Fin r) (Fin r) K) {t : K} {c : ℝ} (ht : 1 ≤ ‖t‖) (hc : ∀ (x y : K) (b : ℝ), ‖x‖ ≤ b → ‖y‖ ≤ b → ‖t * x + (1 - t) * y‖ ≤ c * b)
    (A : Matrix (Fin r) (Fin r) K) (h : ∀ i j, ‖A i j‖ ≤ ‖t‖) : ‖(ξ + A).det‖ ≤ c ^ r * htAt ξ := by
  have h0 : 0 < ‖t‖ := by linarith
  have t0 : t ≠ 0 := norm_pos_iff.1 h0
  suffices ∀ (S : Finset (Fin r)) (A : Matrix (Fin r) (Fin r) K), (∀ i j, ‖A i j‖ ≤ ‖t‖) → (∀ i ∉ S, ∀ j, ‖A i j‖ ≤ 1) →
      ‖(ξ + A).det‖ ≤ c ^ S.card * htAt ξ by simpa using this Finset.univ A h (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun A _ h => by simpa using le_htAt ξ fun i j => h i (by simp) j
  | insert i S hi ih =>
    intro A h h'
    have e : (ξ + A).det = t * (ξ + A.updateRow i (t⁻¹ • A i)).det + (1 - t) * (ξ + A.updateRow i 0).det := by
      rw [add_updateRow, add_updateRow, ← det_updateRow_smul, ← det_updateRow_smul, ← det_updateRow_add]
      congr 1
      ext k l
      by_cases e : k = i
      · simp [updateRow_apply, e]; field_simp; ring
      · simp [updateRow_apply, e]
    have k : ∀ u : Fin r → K, (∀ j, ‖u j‖ ≤ 1) → ‖(ξ + A.updateRow i u).det‖ ≤ c ^ S.card * htAt ξ := by
      intro u hu
      refine ih _ (fun k l => ?_) fun k hk l => ?_
      · by_cases e : k = i
        · simpa [updateRow_apply, e] using (hu l).trans ht
        · simpa [updateRow_apply, e] using h k l
      · by_cases e : k = i
        · simpa [updateRow_apply, e] using hu l
        · simpa [updateRow_apply, e] using h' k (by simp [e, hk]) l
    rw [e, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    refine hc _ _ _ (k _ fun j => ?_) (k _ (by simp))
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ h0, mul_one]
    exact h i j

theorem norm_det_add_le_three_mul (ξ A : Matrix (Fin r) (Fin r) K) (t : K) (ht : 1 ≤ ‖t‖) (h : ∀ i j, ‖A i j‖ ≤ ‖t‖) : ‖(ξ + A).det‖ ≤ (3 * ‖t‖) ^ r * htAt ξ := by
  refine stretch ξ ht (fun x y b hx hy => (norm_add_le _ _).trans ?_) A h
  have h1 : ‖1 - t‖ ≤ 2 * ‖t‖ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [norm_mul, norm_mul]
  have := mul_le_mul h1 hy (norm_nonneg _) (by positivity)
  have := mul_le_mul_of_nonneg_left hx (norm_nonneg t)
  linarith

theorem norm_det_add_le_of_ultrametric [IsUltrametricDist K] (ξ A : Matrix (Fin r) (Fin r) K) (t : K) (ht : 1 ≤ ‖t‖) (h : ∀ i j, ‖A i j‖ ≤ ‖t‖) :
    ‖(ξ + A).det‖ ≤ ‖t‖ ^ r * htAt ξ := by
  refine stretch ξ ht (fun x y b hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans ?_) A h
  have h1 : ‖1 - t‖ ≤ ‖t‖ := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simpa using ht)
  rw [norm_mul, norm_mul]
  exact max_le (mul_le_mul_of_nonneg_left hx (norm_nonneg t)) (mul_le_mul h1 hy (norm_nonneg _) (norm_nonneg _))

def Round (K : Type) [NormedField K] : Prop := ∀ (x y : K) (b : ℝ), ‖x + y‖ ≤ b → ‖x - y‖ ≤ b → ‖x‖ ≤ b → ‖y‖ ≤ b

theorem round_ultra [IsUltrametricDist K] : Round K := fun x y b h _ h' => by
  rw [show y = x + y + -x by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by simpa using h'))

theorem round_two (h2 : ‖(2 : K)‖ = 2) : Round K := fun x y b h h' _ => by
  have := norm_sub_le (x + y) (x - y)
  rw [show x + y - (x - y) = 2 * y by ring, norm_mul, h2] at this
  linarith

theorem erase (hK : Round K) (ξ : Matrix (Fin r) (Fin r) K) (S : Finset (Fin r)) : ∀ A : Matrix (Fin r) (Fin r) K, (∀ i j, ‖A i j‖ ≤ 1) →
    ‖((of fun i j => if i ∈ S then 0 else ξ i j) + A).det‖ ≤ htAt ξ := by
  induction S using Finset.induction_on with
  | empty => exact fun A h => le_htAt ξ h
  | insert i S hi ih =>
    intro A h
    set η : Matrix (Fin r) (Fin r) K := of fun i j => if i ∈ S then 0 else ξ i j with hη
    have e : (of fun k j => if k ∈ insert i S then 0 else ξ k j) + A = (η + A).updateRow i (A i) := by
      ext k l
      by_cases e : k = i <;> simp [updateRow_apply, e, hη]
    have k : ∀ u : Fin r → K, (∀ j, ‖u j‖ ≤ 1) → ‖((η + A).updateRow i (η i)).det + ((η + A).updateRow i u).det‖ ≤ htAt ξ := by
      intro u hu
      rw [← det_updateRow_add, ← add_updateRow]
      refine ih _ fun k l => ?_
      by_cases e : k = i
      · simpa [updateRow_apply, e] using hu l
      · simpa [updateRow_apply, e] using h k l
    rw [e]
    refine hK ((η + A).updateRow i (η i)).det _ _ (k _ (h i)) ?_ ?_
    · have := k ((-1 : K) • A i) (by simpa using h i)
      rwa [det_updateRow_smul, neg_one_mul, ← sub_eq_add_neg] at this
    · have := k ((0 : K) • A i) (by simp)
      rwa [det_updateRow_smul, zero_mul, add_zero] at this

theorem norm_one_le (i j : ι) : ‖(1 : Matrix ι ι K) i j‖ ≤ 1 := by
  rw [one_apply]; split_ifs <;> simp

theorem one_le_htAt (hK : Round K) (ξ : Matrix (Fin r) (Fin r) K) : 1 ≤ htAt ξ := by
  have := erase hK ξ Finset.univ 1 norm_one_le
  simp only [Finset.mem_univ, ite_true] at this
  rwa [show (of fun _ _ => (0 : K) : Matrix (Fin r) (Fin r) K) = 0 from rfl, zero_add, det_one, norm_one] at this

theorem entry_le_htAt (hK : Round K) (ξ : Matrix (Fin r) (Fin r) K) (i j : Fin r) : ‖ξ i j‖ ≤ htAt ξ := by
  have := erase hK ξ {i}ᶜ (((1 : Matrix _ _ K).updateRow j 0).submatrix (Equiv.swap i j) id) fun k l => by
    rw [submatrix_apply, updateRow_apply]; split_ifs
    · simp
    · exact norm_one_le _ _
  have e : (of fun k l => if k ∈ ({i}ᶜ : Finset (Fin r)) then 0 else ξ k l) + ((1 : Matrix _ _ K).updateRow j 0).submatrix (Equiv.swap i j) id =
      ((1 : Matrix _ _ K).updateRow j (ξ i)).submatrix (Equiv.swap i j) id := by
    ext k l
    by_cases e : k = i
    · simp [e]
    · have : Equiv.swap i j k ≠ j := fun h => e (by simpa using congrArg (Equiv.swap i j) h)
      simp [updateRow_apply, e, this]
  rw [e, det_permute, ← cramer_transpose_apply, transpose_one, cramer_one, norm_mul] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i j)) with e | e <;> simpa [e] using this

theorem htAt_eq_one [IsUltrametricDist K] {ξ : Matrix (Fin r) (Fin r) K} (h : ∀ i j, ‖ξ i j‖ ≤ 1) : htAt ξ = 1 := by
  refine le_antisymm (htAt_le fun A hA => ?_) (one_le_htAt round_ultra ξ)
  simpa using det_le' (A := ξ + A) (u := 1) (w := 1) fun i j => by
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (hA i j))

theorem htAt_move {κ κ' l l' : Matrix (Fin r) (Fin r) K} (h : κ * l = 1) (h' : l' * κ' = 1) (ξ A : Matrix (Fin r) (Fin r) K) {b : ℝ}
    (hb : ∀ B : Matrix (Fin r) (Fin r) K, (∀ i j, ‖B i j‖ ≤ 1) → ‖(ξ + (A + l * B * l')).det‖ ≤ b) :
    htAt (κ * (ξ + A) * κ') ≤ ‖κ.det‖ * ‖κ'.det‖ * b := by
  refine htAt_le fun B hB => ?_
  have : κ * (ξ + A) * κ' + B = κ * (ξ + (A + l * B * l')) * κ' := by
    rw [← add_assoc, mul_add κ (ξ + A), add_mul, ← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc B, h', mul_one]
  rw [this, det_mul, det_mul, norm_mul, norm_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (hb B hB) (by positivity)

theorem htAt_block {r' : ℕ} (ξ : Matrix (Fin r) (Fin r) K) (ξ' : Matrix (Fin r') (Fin r') K) (A : Matrix (Fin r) (Fin r') K) :
    htAt ξ * htAt ξ' ≤ htAt (blocks ξ A 0 ξ') := by
  have k : ∀ B : Matrix (Fin r) (Fin r) K, (∀ i j, ‖B i j‖ ≤ 1) → ∀ B' : Matrix (Fin r') (Fin r') K, (∀ i j, ‖B' i j‖ ≤ 1) →
      ‖(ξ + B).det‖ * ‖(ξ' + B').det‖ ≤ htAt (blocks ξ A 0 ξ') := by
    intro B hB B' hB'
    have := le_htAt (blocks ξ A 0 ξ') (A := blocks B 0 0 B') fun i j => by
      rw [blocks, submatrix_apply]
      rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp [hB, hB']
    rwa [show blocks ξ A 0 ξ' + blocks B 0 0 B' = (fromBlocks ξ A 0 ξ' + fromBlocks B 0 0 B').submatrix finSumFinEquiv.symm finSumFinEquiv.symm from rfl,
      det_submatrix_equiv_self, fromBlocks_add, add_zero (0 : Matrix _ _ K), det_fromBlocks_zero₂₁, norm_mul] at this
  rcases (htAt_nonneg ξ').eq_or_lt with e | e
  · rw [← e, mul_zero]; exact htAt_nonneg _
  rw [← le_div_iff₀ e]
  refine htAt_le fun B hB => ?_
  rw [le_div_iff₀ e]
  rcases (norm_nonneg (ξ + B).det).eq_or_lt with e' | e'
  · rw [← e', zero_mul]; exact htAt_nonneg _
  rw [← le_div_iff₀' e']
  exact htAt_le fun B' hB' => (le_div_iff₀' e').2 (k B hB B' hB')

theorem border (y b : Fin r → K) (B : Matrix (Fin r) (Fin r) K) {s t : ℝ} (hB : ∀ i j, ‖B i j‖ ≤ 1) (hs : 1 ≤ s) (ht : 1 ≤ t) (hy : ∀ i, ‖y i‖ ≤ s)
    (hb : ∀ i, ‖b i‖ ≤ t) : ∃ (A : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) K) (u w : Fin r ⊕ Unit → ℝ), (∀ i j, ‖A i j‖ ≤ u i * w j) ∧
      (vecMulVec y b + B).det = A.det ∧ (∏ i, u i) * ∏ i, w i = s * t := by
  refine ⟨fromBlocks B (-replicateCol Unit y) (replicateRow Unit b) 1, Sum.elim 1 fun _ => t, Sum.elim 1 fun _ => s, ?_, ?_, by simp [mul_comm]⟩
  · rintro (i | i) (j | j) <;> simp [hB, hy, hb]
    nlinarith
  · rw [det_fromBlocks_one₂₂, Matrix.neg_mul, sub_neg_eq_add, add_comm, vecMulVec_eq Unit]

theorem htAt_one {y b : Fin r → K} {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hy : ∀ i, ‖y i‖ ≤ s) (hb : ∀ i, ‖b i‖ ≤ t) :
    htAt (vecMulVec y b) ≤ (r + 1).factorial * (s * t) := htAt_le fun B hB => by
  obtain ⟨A, u, w, h, e, e'⟩ := border y b B hB hs ht hy hb
  rw [e, ← e']
  simpa using det_le h

theorem htAt_one' [IsUltrametricDist K] {y b : Fin r → K} {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hy : ∀ i, ‖y i‖ ≤ s) (hb : ∀ i, ‖b i‖ ≤ t) :
    htAt (vecMulVec y b) ≤ s * t := htAt_le fun B hB => by
  obtain ⟨A, u, w, h, e, e'⟩ := border y b B hB hs ht hy hb
  rw [e, ← e']
  exact det_le' h

end AdelicMatrixHeights
end GeneralLinearForms.Arcs
