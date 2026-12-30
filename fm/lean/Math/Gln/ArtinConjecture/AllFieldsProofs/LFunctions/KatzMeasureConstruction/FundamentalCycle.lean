import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.FundamentalCycle
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsLemmas.FundamentalCycle
open ArtinAllFieldsProofs.Z.X Finset

theorem cob_eq_sum {I A : Type} [AddCommGroup A] (l : List I) : ∀ c : List I → A,
    ArtinSoluble.Z.K.cob c l = ∑ i ∈ range l.length, (-1 : ℤ) ^ i • c (l.eraseIdx i) := by
  induction l with
  | nil => intro c; simp [ArtinSoluble.Z.K.cob]
  | cons x s ih =>
    intro c
    rw [ArtinSoluble.Z.K.cob, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, pow_succ, pow_zero, one_smul,
      mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
    abel

theorem map_range_eraseIdx {B : Type} (f g : ℕ → B) (m i : ℕ) (h : ∀ k, k < m → k ≠ i → f k = g k) :
    ((List.range m).map f).eraseIdx i = ((List.range m).map g).eraseIdx i := by
  rw [List.eraseIdx_map, List.eraseIdx_map]
  apply List.map_congr_left
  intro k hk
  obtain ⟨j, hj, hji, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 hk
  simp only [List.getElem_range]
  apply h
  · simpa using hj
  · exact hji

variable {G : Type} [CommGroup G] {A : Type} [AddCommGroup A]

theorem inner {n : ℕ} (u : Fin n → G) (c : List G → A) (i : ℕ) (h0 : 0 < i) (hn : i < n) :
    ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) • c ((stdList u π).eraseIdx i) = 0 := by
  let a : Fin n := ⟨i - 1, by omega⟩
  let b : Fin n := ⟨i, hn⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this; omega
  have he : ∀ π : Equiv.Perm (Fin n),
      (stdList u (π * Equiv.swap a b)).eraseIdx i = (stdList u π).eraseIdx i := by
    intro π
    unfold stdList
    apply map_range_eraseIdx
    intro k _ hk
    conv_rhs => rw [← Equiv.prod_comp (Equiv.swap a b)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : j.val < k ↔ (Equiv.swap a b j).val < k := by
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2 <;> subst_vars <;> simp [a, b] <;> omega
    simp only [Equiv.Perm.mul_apply, hj]
  refine Finset.sum_involution (fun π _ => π * Equiv.swap a b) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro π _
    rw [he π, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
    simp
  · intro π _ _ h
    exact hab (Equiv.swap_eq_refl_iff.1 (mul_left_cancel (h.trans (mul_one π).symm)))
  · intro π _
    simp [mul_assoc]

theorem first {m : ℕ} (u : Fin (m + 1) → G) (π : Equiv.Perm (Fin (m + 1))) :
    (stdList u π).eraseIdx 0 =
      ((stdList u (π * finRotate (m + 1))).eraseIdx (m + 1)).map (u (π 0) * ·) := by
  have last : ∀ f : ℕ → G, ((List.range (m + 1 + 1)).map f).eraseIdx (m + 1) = (List.range (m + 1)).map f := by
    intro f
    rw [List.range_succ, List.map_append, List.eraseIdx_append_of_length_le (by simp)]
    simp
  unfold stdList
  rw [last, List.range_succ_eq_map (n := m + 1), List.map_cons, List.eraseIdx_cons_zero, List.map_map, List.map_map]
  apply List.map_congr_left
  intro k hk
  have hk' : k < m + 1 := List.mem_range.1 hk
  simp only [Function.comp]
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  have hl : ¬ (Fin.last m).val < k := by simp; omega
  rw [if_neg hl, mul_one]
  simp [Fin.coeSucc_eq_succ]

end ArtinAllFieldsLemmas.FundamentalCycle

namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsLemmas.FundamentalCycle

theorem headCycle_holds : HeadCycle := by
  unfold HeadCycle
  intro G _ A _ n u c hc hinv
  cases n with
  | zero => simp [stdList, ArtinSoluble.Z.K.cob, hc]
  | succ m =>
    simp only [cob_eq_sum, Finset.smul_sum, smul_comm (Equiv.Perm.sign _ : ℤ)]
    have hlen : ∀ π, (stdList u π).length = m + 1 + 1 := by simp [stdList]
    simp only [hlen]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [inner u c (i + 1) (by omega) (by simpa using hi), smul_zero])]
    rw [zero_add, pow_zero, one_smul, ← Equiv.sum_comp (Equiv.mulRight (finRotate (m + 1)))
      (fun π => (Equiv.Perm.sign π : ℤ) • c ((stdList u π).eraseIdx (m + 1)))]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun π _ => ?_
    have hγ : c ((stdList u π).eraseIdx 0) = c ((stdList u (π * finRotate (m + 1))).eraseIdx (m + 1)) := by
      rw [first]
      exact hinv _ (Subgroup.subset_closure ⟨_, rfl⟩) _
    simp only [Equiv.coe_mulRight, hγ, Equiv.Perm.sign_mul, sign_finRotate, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [smul_smul, ← add_smul]
    convert zero_smul ℤ _
    have : ((-1 : ℤ)) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    simp only [Units.val_neg, Units.val_one, pow_succ, Nat.add_sub_cancel]
    linear_combination -(Equiv.Perm.sign π : ℤ) * this

end ArtinAllFieldsProofs.Z.X
