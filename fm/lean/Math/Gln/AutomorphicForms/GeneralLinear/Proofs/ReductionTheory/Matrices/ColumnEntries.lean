import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.MatrixSubgroups

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {R : Type} [CommRing R] {n : ℕ}

theorem sum_castLE {p : ℕ} (h : p ≤ n) (f : Fin n → R) (hf : ∀ c : Fin n, p ≤ c.val → f c = 0) :
    ∑ c, f c = ∑ c : Fin p, f (Fin.castLE h c) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun i hi => hf i ?_) (fun _ => rfl)
  by_contra hlt
  exact hi ⟨⟨i.val, not_le.1 hlt⟩, Fin.ext rfl⟩

theorem col_apply (l : ℕ) (x : Fin l → R) (a b : Fin n) : (col l x : GL (Fin n) R).val a b =
    (if a = b then 1 else 0) + if h : a.val < l ∧ b.val = l then x ⟨a, h.1⟩ else 0 := by
  show (1 + blk _ : Matrix (Fin n) (Fin n) R) a b = _
  rw [Matrix.add_apply, one_apply]
  congr 1
  simp only [blk, of_apply]
  by_cases h1 : a.val < l <;> by_cases h2 : b.val = l <;> simp [h1, h2]

theorem inc_mul_apply {m : ℕ} {ι : Type} (M : Matrix (Fin m) ι R) (i : Fin n) (c : ι) :
    (inc R n m * M) i c = if e : i.val < m then M ⟨i, e⟩ c else 0 := by
  rw [mul_apply]
  split_ifs with e
  · rw [Finset.sum_eq_single ⟨i.val, e⟩]
    · simp [inc]
    · intro d _ hd
      have : i.val ≠ d.val := fun e' => hd (Fin.ext e'.symm)
      simp [inc, this]
    · simp
  · refine Finset.sum_eq_zero fun d _ => ?_
    have : i.val ≠ d.val := fun e' => e (e' ▸ d.2)
    simp [inc, this]

theorem mul_inclusion_transpose_apply {m : ℕ} {ι : Type} (N : Matrix ι (Fin m) R) (i : ι) (j : Fin n) :
    (N * (inc R n m)ᵀ) i j = if e : j.val < m then N i ⟨j, e⟩ else 0 := by
  rw [mul_apply]
  split_ifs with e
  · rw [Finset.sum_eq_single ⟨j.val, e⟩]
    · simp [inc]
    · intro d _ hd
      have : j.val ≠ d.val := fun e' => hd (Fin.ext e'.symm)
      simp [inc, this]
    · simp
  · refine Finset.sum_eq_zero fun d _ => ?_
    have : j.val ≠ d.val := fun e' => e (e' ▸ d.2)
    simp [inc, this]

theorem up_apply {m : ℕ} (h : m ≤ n) (a : GL (Fin m) R) (i j : Fin n) : (up h a).val i j =
    if e : i.val < m ∧ j.val < m then a.val ⟨i, e.1⟩ ⟨j, e.2⟩ else if i = j then 1 else 0 := by
  show (1 + inc R n m * (a.val - 1) * (inc R n m)ᵀ : Matrix (Fin n) (Fin n) R) i j = _
  rw [Matrix.add_apply, mul_inclusion_transpose_apply, one_apply]
  by_cases ej : j.val < m
  · rw [dif_pos ej, inc_mul_apply]
    by_cases ei : i.val < m
    · rw [dif_pos ei, dif_pos ⟨ei, ej⟩, Matrix.sub_apply, one_apply]; simp [Fin.ext_iff]
    · rw [dif_neg ei, dif_neg (fun e => ei e.1)]; simp
  · rw [dif_neg ej, dif_neg (fun e => ej e.2)]; simp

theorem columnUnipotent_col (l : ℕ) (x : Fin l → R) : IsUnipotentTrivialColumns₂ l (col l x : GL (Fin n) R) := by
  refine ⟨fun a b hab => ?_, fun a b hb hne => ?_⟩
  · rw [col_apply, dif_neg, add_zero]
    rintro ⟨h1, h2⟩
    have : b.val ≤ a.val := hab
    omega
  · rw [col_apply, if_neg hne, dif_neg, add_zero]
    rintro ⟨_, h2⟩; omega

theorem col_add (l : ℕ) (x x' : Fin l → R) : (col l (x + x') : GL (Fin n) R) = col l x * col l x' := by
  apply Units.ext
  show (1 : Matrix (Fin n) (Fin n) R) + blk _ = (1 + blk _) * (1 + blk _)
  rw [add_mul, mul_add, mul_add, blk_mul, one_mul, one_mul, mul_one, add_zero, add_assoc]
  congr 1
  ext a b
  simp only [blk, of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp [add_comm]

theorem col_zero (l : ℕ) : (col l (0 : Fin l → R) : GL (Fin n) R) = 1 := by
  apply Units.ext
  ext a b
  rw [col_apply]; simp [one_apply]

theorem mul_col (M : Matrix (Fin n) (Fin n) R) (l : ℕ) (x : Fin l → R) (i j : Fin n) :
    (M * (col l x : GL (Fin n) R).val) i j =
      M i j + if j.val = l then ∑ c : Fin n, (if h : c.val < l then M i c * x ⟨c, h⟩ else 0) else 0 := by
  rw [mul_apply]
  simp_rw [col_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp
  · by_cases hj : j.val = l
    · rw [if_pos hj]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c.val < l <;> simp [hc, hj]
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hj]

theorem col_mul (M : Matrix (Fin n) (Fin n) R) (l : ℕ) (x : Fin l → R) (i j : Fin n) :
    ((col l x : GL (Fin n) R).val * M) i j =
      M i j + if h : i.val < l then x ⟨i, h⟩ * ∑ c : Fin n, (if c.val = l then M c j else 0) else 0 := by
  rw [mul_apply]
  simp_rw [col_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp
  · by_cases hi : i.val < l
    · rw [dif_pos hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c.val = l <;> simp [hc, hi]
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hi]

theorem last_eq_of_pos {l : ℕ} (hl : 0 < l) (x : Fin l → R) : lastEntry x = x ⟨l - 1, by omega⟩ := by
  unfold lastEntry
  rw [Finset.sum_eq_single ⟨l - 1, by omega⟩]
  · rw [if_pos]; show l - 1 + 1 = l; omega
  · intro b _ hb
    rw [if_neg]
    intro e; apply hb; apply Fin.ext; show b.val = l - 1; omega
  · simp

theorem col_sup (l : ℕ) (x : Fin l → R) (p : ℕ) :
    SymmetricFunctions.sup p (col l x : GL (Fin n) R) = if p < l ∧ l < n then lastEntry x else 0 := by
  unfold SymmetricFunctions.sup
  have t0 : ∀ a b : Fin n, a.val + 1 = b.val → b.val ≠ l → (col l x : GL (Fin n) R).val a b = 0 := by
    intro a b hab hb
    rw [col_apply, if_neg (fun e => by rw [e] at hab; omega), dif_neg (fun e => hb e.2), add_zero]
  by_cases hl : 0 < l ∧ l < n
  · rw [Finset.sum_eq_single (⟨l - 1, by omega⟩ : Fin n), Finset.sum_eq_single (⟨l, hl.2⟩ : Fin n)]
    · have t1 : (col l x : GL (Fin n) R).val ⟨l - 1, by omega⟩ ⟨l, hl.2⟩ = x ⟨l - 1, by omega⟩ := by
        rw [col_apply, if_neg (fun e => by have := congrArg Fin.val e; simp at this; omega),
          dif_pos ⟨by show l - 1 < l; omega, rfl⟩, zero_add]
      rw [t1, last_eq_of_pos hl.1]
      by_cases hp : p < l
      · rw [if_pos ⟨by show p ≤ l - 1; omega, by show l - 1 + 1 = l; omega⟩, if_pos ⟨hp, hl.2⟩]
      · rw [if_neg (fun e => hp (by have : p ≤ l - 1 := e.1; omega)), if_neg (fun e => hp e.1)]
    · intro b _ hb
      split_ifs with e
      · exact t0 _ _ e.2 (fun e' => hb (Fin.ext e'))
      · rfl
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with e
      · exact t0 _ _ e.2 (fun e' => ha (Fin.ext (by show a.val = l - 1; omega)))
      · rfl
    · simp
  · rw [if_neg (fun e => hl ⟨by omega, e.2⟩)]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with e
    · exact t0 _ _ e.2 (fun e' => hl ⟨by omega, e' ▸ b.2⟩)
    · rfl

end GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation
