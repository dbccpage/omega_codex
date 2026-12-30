import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalConjugationBounds
open Matrix

variable {K : Type} [NormedField K] [IsUltrametricDist K]

def IsIntegralMatrix₉ {ι κ : Type} (A : Matrix ι κ K) : Prop := ∀ i j, ‖A i j‖ ≤ 1

def IntInv {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) : Prop :=
  IsIntegralMatrix₉ A ∧ ∃ A' : Matrix ι ι K, IsIntegralMatrix₉ A' ∧ A * A' = 1

theorem IsIntegralMatrix₉.mul {ι κ μ : Type} [Fintype κ] {A : Matrix ι κ K} {B : Matrix κ μ K} (hA : IsIntegralMatrix₉ A) (hB : IsIntegralMatrix₉ B) :
    IsIntegralMatrix₉ (A * B) := fun i j => by
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hA i k) (norm_nonneg _) (hB k j)

theorem IsIntegralMatrix₉.one {ι : Type} [DecidableEq ι] : IsIntegralMatrix₉ (1 : Matrix ι ι K) := fun i j => by
  by_cases h : i = j
  · subst h; simp
  · simp [one_apply_ne h]

theorem IsIntegralMatrix₉.add {ι κ : Type} {A B : Matrix ι κ K} (hA : IsIntegralMatrix₉ A) (hB : IsIntegralMatrix₉ B) : IsIntegralMatrix₉ (A + B) := fun i j => by
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem IsIntegralMatrix₉.neg {ι κ : Type} {A : Matrix ι κ K} (hA : IsIntegralMatrix₉ A) : IsIntegralMatrix₉ (-A) := fun i j => by
  rw [neg_apply, norm_neg]; exact hA i j

theorem IsIntegralMatrix₉.zero {ι κ : Type} : IsIntegralMatrix₉ (0 : Matrix ι κ K) := fun i j => by simp

theorem IsIntegralMatrix₉.submatrix {ι κ ι' κ' : Type} {A : Matrix ι κ K} (hA : IsIntegralMatrix₉ A) (f : ι' → ι) (g : κ' → κ) :
    IsIntegralMatrix₉ (A.submatrix f g) := fun i j => hA (f i) (g j)

theorem IsIntegralMatrix₉.fromBlocks {ι κ ι' κ' : Type} {A : Matrix ι κ K} {B : Matrix ι κ' K} {C : Matrix ι' κ K}
    {D : Matrix ι' κ' K} (hA : IsIntegralMatrix₉ A) (hB : IsIntegralMatrix₉ B) (hC : IsIntegralMatrix₉ C) (hD : IsIntegralMatrix₉ D) :
    IsIntegralMatrix₉ (Matrix.fromBlocks A B C D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  exacts [hA i j, hB i j, hC i j, hD i j]

theorem IntInv.one {ι : Type} [Fintype ι] [DecidableEq ι] : IntInv (1 : Matrix ι ι K) :=
  ⟨IsIntegralMatrix₉.one, 1, IsIntegralMatrix₉.one, mul_one 1⟩

theorem IntInv.mul {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι K} (hA : IntInv A) (hB : IntInv B) :
    IntInv (A * B) := by
  obtain ⟨hA, A', hA', eA⟩ := hA
  obtain ⟨hB, B', hB', eB⟩ := hB
  refine ⟨hA.mul hB, B' * A', hB'.mul hA', ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, eB, Matrix.one_mul, eA]

theorem IntInv.inv_mul {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K} (hA : IntInv A) :
    ∃ A' : Matrix ι ι K, IsIntegralMatrix₉ A' ∧ A * A' = 1 ∧ A' * A = 1 := by
  obtain ⟨-, A', hA', e⟩ := hA
  exact ⟨A', hA', e, (Matrix.mul_eq_one_comm_of_card_eq ι ι K rfl).mp e⟩

theorem IntInv.block {ι κ ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι']
    [DecidableEq ι'] (e : κ ⊕ ι' ≃ ι) {A : Matrix ι' ι' K} (hA : IntInv A) :
    IntInv ((Matrix.fromBlocks (1 : Matrix κ κ K) 0 0 A).submatrix e.symm e.symm) := by
  obtain ⟨hA, A', hA', eA⟩ := hA
  refine ⟨(IsIntegralMatrix₉.fromBlocks IsIntegralMatrix₉.one IsIntegralMatrix₉.zero IsIntegralMatrix₉.zero hA).submatrix _ _,
    (Matrix.fromBlocks (1 : Matrix κ κ K) 0 0 A').submatrix e.symm e.symm,
    (IsIntegralMatrix₉.fromBlocks IsIntegralMatrix₉.one IsIntegralMatrix₉.zero IsIntegralMatrix₉.zero hA').submatrix _ _, ?_⟩
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  simp [eA]

theorem IntInv.perm {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι K} (hB : IntInv B) (σ : ι ≃ ι) :
    IntInv (B.submatrix id σ) := by
  obtain ⟨hB, B', hB', eB⟩ := hB
  refine ⟨hB.submatrix _ _, B'.submatrix σ id, hB'.submatrix _ _, ?_⟩
  rw [← eB]
  ext i j
  simp only [mul_apply, submatrix_apply, id]
  exact Equiv.sum_comp σ (fun k => B i k * B' k j)

theorem mul_col {ι : Type} [Fintype ι] [DecidableEq ι] (a0 : ι) (E X : Matrix ι ι K)
    (hE : ∀ i k, k ≠ a0 → E i k = 0) (i j : ι) : (E * X) i j = E i a0 * X a0 j := by
  rw [mul_apply, Finset.sum_eq_single a0 (fun k _ hk => by rw [hE i k hk, zero_mul]) (by simp)]

theorem mul_row {ι : Type} [Fintype ι] [DecidableEq ι] (a0 : ι) (X F : Matrix ι ι K)
    (hF : ∀ k j, k ≠ a0 → F k j = 0) (i j : ι) : (X * F) i j = X i a0 * F a0 j := by
  rw [mul_apply, Finset.sum_eq_single a0 (fun k _ hk => by rw [hF k j hk, mul_zero]) (by simp)]

theorem smith_aux (m : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = m →
    ∀ M : Matrix ι ι K, M.det ≠ 0 → ∃ (A B : Matrix ι ι K) (d : ι → K),
      IntInv A ∧ IntInv B ∧ (∀ i, d i ≠ 0) ∧ M = A * diagonal d * B := by
  induction m with
  | zero =>
    intro ι _ _ hι M _
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hι
    exact ⟨1, 1, fun _ => 1, IntInv.one, IntInv.one, fun _ => one_ne_zero, Subsingleton.elim _ _⟩
  | succ m ih =>
    intro ι _ _ hι M hM
    have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨⟨a0, b0⟩, hmax⟩ := Finite.exists_max (fun x : ι × ι => ‖M x.1 x.2‖)
    set σ : ι ≃ ι := Equiv.swap a0 b0 with hσ
    set M₁ := M.submatrix id σ with hM₁
    have h₁ : M = M₁.submatrix id σ := by
      ext i j; simp [hM₁, hσ, Equiv.swap_apply_self]
    have hdet₁ : M₁.det ≠ 0 := by
      rw [hM₁, det_permute']
      refine mul_ne_zero ?_ hM
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    set m0 := M₁ a0 a0 with hyp442
    have hmax₁ : ∀ i j, ‖M₁ i j‖ ≤ ‖m0‖ := fun i j => by
      have : m0 = M a0 b0 := by simp [hyp442, hM₁, hσ]
      rw [this]; exact hmax (i, σ j)
    have hm0 : m0 ≠ 0 := by
      intro h0
      apply hdet₁
      have : M₁ = 0 := by
        ext i j
        have := hmax₁ i j
        rw [h0, norm_zero] at this
        simpa using norm_le_zero_iff.1 this
      rw [this, det_zero]
    set E : Matrix ι ι K := of fun i j => if j = a0 ∧ i ≠ a0 then M₁ i a0 / m0 else 0 with hE
    set F : Matrix ι ι K := of fun i j => if i = a0 ∧ j ≠ a0 then M₁ a0 j / m0 else 0 with hF
    have hEc : ∀ i k, k ≠ a0 → E i k = 0 := fun i k hk => by simp [hE, hk]
    have hFr : ∀ k j, k ≠ a0 → F k j = 0 := fun k j hk => by simp [hF, hk]
    have hEa : E a0 a0 = 0 := by simp [hE]
    have hFa : F a0 a0 = 0 := by simp [hF]
    have hEint : IsIntegralMatrix₉ E := fun i j => by
      simp only [hE, of_apply]
      split_ifs
      · rw [norm_div]; exact div_le_one_of_le₀ (hmax₁ i a0) (norm_nonneg _)
      · simp
    have hFint : IsIntegralMatrix₉ F := fun i j => by
      simp only [hF, of_apply]
      split_ifs
      · rw [norm_div]; exact div_le_one_of_le₀ (hmax₁ a0 j) (norm_nonneg _)
      · simp
    have hEE : E * E = 0 := by ext i j; rw [mul_col a0 E E hEc]; simp [hE]
    have hFF : F * F = 0 := by ext i j; rw [mul_row a0 F F hFr]; simp [hF]
    have hL : IntInv (1 + E) := ⟨IsIntegralMatrix₉.one.add hEint, 1 - E, by rw [sub_eq_add_neg]; exact IsIntegralMatrix₉.one.add hEint.neg,
      by rw [add_mul, one_mul, mul_sub, mul_one, hEE, sub_zero, sub_add_cancel]⟩
    have hU : IntInv (1 + F) := ⟨IsIntegralMatrix₉.one.add hFint, 1 - F, by rw [sub_eq_add_neg]; exact IsIntegralMatrix₉.one.add hFint.neg,
      by rw [add_mul, one_mul, mul_sub, mul_one, hFF, sub_zero, sub_add_cancel]⟩
    set M₂ : Matrix ι ι K := of fun i j => if i = a0 then (if j = a0 then m0 else 0) else
      if j = a0 then 0 else M₁ i j - M₁ i a0 * M₁ a0 j / m0 with hM₂
    have hm0' : M₁ a0 a0 ≠ 0 := hm0
    have hfac : M₁ = (1 + E) * M₂ * (1 + F) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul]
      ext i j
      rw [Matrix.add_apply, mul_row a0 _ F hFr, Matrix.add_apply, Matrix.add_apply, mul_col a0 E M₂ hEc, mul_col a0 E M₂ hEc]
      by_cases hi : i = a0 <;> by_cases hj : j = a0
      · subst hi; subst hj; simp [hM₂, hE, hF, hyp442]
      · subst hi; simp [hM₂, hE, hF, hj, hyp442]; field_simp [hm0']
      · subst hj; simp [hM₂, hE, hF, hi, hyp442]; field_simp [hm0']
      · simp [hM₂, hE, hF, hi, hj]; field_simp; ring
    have hdet₂ : M₂.det ≠ 0 := by
      intro h0; apply hdet₁; rw [hfac, det_mul, det_mul, h0, mul_zero, zero_mul]
    set e : {i : ι // i = a0} ⊕ {i : ι // ¬ i = a0} ≃ ι := Equiv.sumCompl (fun i : ι => i = a0) with he
    set S : Matrix {i : ι // ¬ i = a0} {i : ι // ¬ i = a0} K := of fun i j => M₂ i j with hS
    have : Unique {i : ι // i = a0} := ⟨⟨⟨a0, rfl⟩⟩, fun x => Subtype.ext x.2⟩
    have hblock : M₂.submatrix e e = fromBlocks (diagonal fun _ => m0) 0 0 S := by
      ext i j
      rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
      · subst hi; subst hj; simp [he, hM₂]
      · subst hi; simp [he, hM₂, hj]
      · subst hj; simp [he, hM₂, hi]
      · simp [he, hS]
    have hdetS : S.det ≠ 0 := by
      intro h0; apply hdet₂
      rw [← det_submatrix_equiv_self e M₂, hblock, det_fromBlocks_zero₂₁, h0, mul_zero]
    have hcard : Fintype.card {i : ι // ¬ i = a0} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    obtain ⟨A', B', d', hA', hB', hd', hSfac⟩ := ih _ hcard S hdetS
    set d : ι → K := fun i => if h : i = a0 then m0 else d' ⟨i, h⟩ with hd
    have hdiag : (fromBlocks (diagonal fun _ : {i : ι // i = a0} => m0) 0 0 (diagonal d')).submatrix e.symm e.symm =
        diagonal d := by
      rw [fromBlocks_diagonal, submatrix_diagonal_equiv]
      congr 1
      funext i
      by_cases h : i = a0
      · subst h; simp [he, hd]
      · simp [he, hd, h, Equiv.sumCompl_symm_apply_of_neg]
    have hM₂fac : M₂ = (fromBlocks (1 : Matrix {i : ι // i = a0} {i : ι // i = a0} K) 0 0 A').submatrix e.symm e.symm *
        diagonal d * (fromBlocks (1 : Matrix {i : ι // i = a0} {i : ι // i = a0} K) 0 0 B').submatrix e.symm e.symm := by
      have h3 : M₂ = (fromBlocks (diagonal fun _ : {i : ι // i = a0} => m0) 0 0 S).submatrix e.symm e.symm := by
        rw [← hblock]; simp
      have h4 : fromBlocks (diagonal fun _ : {i : ι // i = a0} => m0) 0 0 S =
          fromBlocks (1 : Matrix {i : ι // i = a0} {i : ι // i = a0} K) 0 0 A' *
            fromBlocks (diagonal fun _ : {i : ι // i = a0} => m0) 0 0 (diagonal d') *
            fromBlocks (1 : Matrix {i : ι // i = a0} {i : ι // i = a0} K) 0 0 B' := by
        rw [fromBlocks_multiply, fromBlocks_multiply, hSfac]; simp
      rw [h3, h4, ← submatrix_mul_equiv _ _ e.symm e.symm e.symm, ← submatrix_mul_equiv _ _ e.symm e.symm e.symm, hdiag]
    refine ⟨(1 + E) * (fromBlocks (1 : Matrix {i : ι // i = a0} {i : ι // i = a0} K) 0 0 A').submatrix e.symm e.symm,
      ((fromBlocks (1 : Matrix {i : ι // i = a0} {i : ι // i = a0} K) 0 0 B').submatrix e.symm e.symm * (1 + F)).submatrix id σ,
      d, hL.mul (IntInv.block e hA'), ((IntInv.block e hB').mul hU).perm σ, fun i => ?_, ?_⟩
    · by_cases h : i = a0
      · simp [hd, h, hm0]
      · simp [hd, h, hd']
    · have subId : ∀ X Y : Matrix ι ι K, (X * Y).submatrix id σ = X * Y.submatrix id σ := fun X Y => by
        ext i j; simp [mul_apply]
      rw [h₁, hfac, hM₂fac, ← subId]
      congr 1
      simp only [Matrix.mul_assoc]

end ArtinAllFieldsProofs.DiagonalConjugationBounds
