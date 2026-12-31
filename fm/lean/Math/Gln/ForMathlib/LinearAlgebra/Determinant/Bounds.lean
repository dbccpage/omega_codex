import Gln.ForMathlib.Compatibility02.Lemmas

namespace Matrix

variable {F R S κ : Type*} [CommRing R] [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
  [FunLike F R S] [RingSeminormClass F R S] [Fintype κ] [DecidableEq κ] {ν : F} {A : Matrix κ κ R}
  {a c : κ → S}

theorem apply_sign_smul_prod_le (one_le : ν 1 ≤ 1) (le : ∀ i j, ν (A i j) ≤ a i * c j)
    (σ : Equiv.Perm κ) : ν (σ.sign • ∏ j, A (σ j) j) ≤ (∏ i, a i) * ∏ j, c j :=
  calc ν (σ.sign • ∏ j, A (σ j) j) = ν (∏ j, A (σ j) j) := by
        obtain sign_eq | sign_eq := Int.units_eq_one_or σ.sign <;> simp [sign_eq]
    _ ≤ ∏ j, ν (A (σ j) j) :=
        Finset.le_prod_of_submultiplicative_of_nonneg ν (apply_nonneg ν) one_le
          (map_mul_le_mul ν) _ _
    _ ≤ ∏ j, a (σ j) * c j := by
        gcongr with j
        exact le _ j
    _ = (∏ i, a i) * ∏ j, c j := by rw [Finset.prod_mul_distrib, Equiv.prod_comp σ a]

theorem apply_det_le_factorial_mul (one_le : ν 1 ≤ 1) (le : ∀ i j, ν (A i j) ≤ a i * c j) :
    ν A.det ≤ (Fintype.card κ).factorial * ((∏ i, a i) * ∏ j, c j) := by
  grw [det_apply, Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν),
    Finset.sum_le_sum fun σ _ ↦ apply_sign_smul_prod_le one_le le σ]
  simp [Fintype.card_perm]

theorem _root_.IsNonarchimedean.apply_det_le_prod_mul_prod [Nontrivial R] {w : AbsoluteValue R S}
    (hw : IsNonarchimedean w) (le : ∀ i j, w (A i j) ≤ a i * c j) :
    w A.det ≤ (∏ i, a i) * ∏ j, c j := by
  rw [det_apply]
  exact (hw.apply_sum_le_sup Finset.univ_nonempty).trans
    (Finset.sup'_le _ _ fun σ _ ↦ apply_sign_smul_prod_le w.map_one.le le σ)

theorem _root_.IsNonarchimedean.apply_det_le_prod [Nontrivial R] {w : AbsoluteValue R S}
    (hw : IsNonarchimedean w) {B : κ → S} (hA : ∀ i j, w (A i j) ≤ B i) : w A.det ≤ ∏ i, B i := by
  simpa using hw.apply_det_le_prod_mul_prod (A := A) (a := B) (c := 1) (by simpa using hA)

theorem _root_.IsNonarchimedean.apply_det_le_of_sub_mul {K : Type*} [Field K] {A : Matrix κ κ K}
    {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) {ρ c : κ → K} {B : ℝ} (hB : 1 ≤ B)
    (hA : ∀ i j, w (A i j - c j * ρ i) ≤ 1) (le : ∀ i j, w (A i j) ≤ B) : w A.det ≤ B := by
  cases isEmpty_or_nonempty κ
  · simpa
  obtain ⟨l, largest⟩ := Finite.exists_max fun i ↦ w (ρ i)
  let t := Function.update (-ρ · / ρ l) l 0
  let A' := of fun i j ↦ A i j + t i * A l j
  have entry_le (i j) : w (A' i j) ≤ if i = l then B else 1 := by
    split_ifs with eq
    · simpa [A', t, eq] using le l j
    have integral : w (t i) ≤ 1 := by
      simpa [t, eq] using div_le_one_of_le₀ (largest i) (w.nonneg _)
    have multiple : t i * ρ l = -ρ i := by
      simpa only [t, Function.update_of_ne eq] using
        div_mul_cancel_of_imp fun zero ↦ by simpa [zero] using largest i
    calc w (A i j + t i * A l j) = w (A i j - c j * ρ i + t i * (A l j - c j * ρ l)) :=
          congrArg w (by linear_combination c j * multiple)
      _ ≤ 1 := (hw ..).trans (max_le (hA i j) (by grw [map_mul, integral, hA, mul_one]))
  rw [← det_eq_of_forall_row_eq_smul_add_const (A := A') t l (by simp [t]) fun _ _ ↦ rfl]
  simpa using hw.apply_det_le_prod entry_le

theorem det_mem_of_forall_mem {A S κ : Type*} [CommRing A] [SetLike S A] [SubringClass S A]
    [Fintype κ] [DecidableEq κ] {s : S} {Y : Matrix κ κ A} (hY : ∀ i j, Y i j ∈ s) : Y.det ∈ s := by
  rw [det_apply']
  exact sum_mem fun σ _ ↦ mul_mem (intCast_mem s _) (prod_mem fun i _ ↦ hY (σ i) i)

theorem _root_.ValuationSubring.mul_det_mem {k : Type*} [Field k] (O : ValuationSubring k)
    {A : Matrix κ κ k} (hA : ∀ i j, A i j ∈ O) {x : κ → k} (row : ∀ j, (∑ i, x i • A i) j ∈ O)
    (l : κ) : x l * A.det ∈ O := by
  have eq : (A.updateRow l (∑ i, x i • A i)).det = x l * A.det := A.det_updateRow_sum l x
  refine eq ▸ det_mem_of_forall_mem fun i j ↦ ?_
  rw [updateRow_apply]
  exact ite_mem.2 ⟨fun _ ↦ row j, fun _ ↦ hA i j⟩

theorem adjugate_mem_of_forall_mem {A S κ : Type*} [CommRing A] [SetLike S A] [SubringClass S A]
    [Fintype κ] [DecidableEq κ] {s : S} {Y : Matrix κ κ A} (hY : ∀ i j, Y i j ∈ s) (i j : κ) :
    Y.adjugate i j ∈ s := by
  rw [adjugate_apply]
  refine det_mem_of_forall_mem fun k l ↦ ?_
  simp only [updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [hY, one_mem, zero_mem]

theorem det_mem_graded_sum_add_sum {M S : Type*} [AddCommMonoid M] [SetLike S R]
    [AddSubgroupClass S R] (𝒜 : M → S) [SetLike.GradedMonoid 𝒜] {T : Matrix κ κ R} {r c : κ → M}
    (h : ∀ i j, T i j ∈ 𝒜 (r i + c j)) : T.det ∈ 𝒜 (∑ i, r i + ∑ j, c j) := by
  rw [det_apply]
  refine sum_mem fun σ _ ↦ zsmul_mem ?_ _
  rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
  exact SetLike.prod_mem_graded 𝒜 _ _ fun i _ ↦ h (σ i) i

theorem det_mem_pow_of_sub_mul_mem {ρ : Type*} [Fintype ρ] {I : Ideal R} {T : Matrix κ κ R}
    {C : Matrix κ ρ R}
    {D : Matrix ρ κ R}
    (congruent : ∀ i j, (T - C * D) i j ∈ I) : T.det ∈ I ^ (Fintype.card κ - Fintype.card ρ) := by
  classical
  let 𝒜 (k : ℤ) := I ^ k.toNat
  have : SetLike.GradedMonoid 𝒜 :=
    { one_mem := by simp [𝒜]
      mul_mem k l _ _ ha hb :=
        Ideal.pow_le_pow_right (by omega) (pow_add I .. ▸ Ideal.mul_mem_mul ha hb) }
  let T' := fromBlocks 1 (-D) C (T - C * D)
  have det_eq : T'.det = T.det := by simp [T', det_fromBlocks_one₁₁]
  let row : ρ ⊕ κ → ℤ := Sum.elim 0 1
  let col : ρ ⊕ κ → ℤ := Sum.elim (-1) 0
  have degree : ∀ i j, T' i j ∈ 𝒜 (row i + col j) := by simpa [T', 𝒜, row, col] using congruent
  simpa [𝒜, row, col, det_eq, ← sub_eq_add_neg] using det_mem_graded_sum_add_sum 𝒜 degree

end Matrix
