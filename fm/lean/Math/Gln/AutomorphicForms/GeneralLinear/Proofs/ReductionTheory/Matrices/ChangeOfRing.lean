import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.MatrixSubgroups

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixChangeOfRing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory

variable {R : Type} [CommRing R] {n : ℕ}

theorem generalLinearGroup_map_val_apply {R' : Type} [CommRing R'] (f : R →+* R') (g : GL (Fin n) R) (a b : Fin n) :
    (GeneralLinearGroup.map f g).val a b = f (g.val a b) := rfl

theorem lastEntry_eq_apply_pred₂ {α : Type} [AddCommMonoid α] {m : ℕ} (hm : 0 < m) (x : Fin m → α) : lastEntry x = x ⟨m - 1, by omega⟩ := by
  unfold lastEntry
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · rw [if_pos (by show m - 1 + 1 = m; omega)]
  · intro c _ hc
    rw [if_neg]
    intro x
    exact hc (Fin.ext (by show c.val = m - 1; omega))
  · simp

theorem lastRow_eq_of_pos₃ {m : ℕ} (hm : 0 < m) (g : GL (Fin m) R) : lastRow₄ g = g.val ⟨m - 1, by omega⟩ := by
  unfold lastRow₄; exact lastEntry_eq_apply_pred₂ hm _

theorem col_ap (l : ℕ) (x : Fin l → R) (a b : Fin n) : (col l x : GL (Fin n) R).val a b =
    (if a = b then 1 else 0) + if h : a.val < l ∧ b.val = l then x ⟨a, h.1⟩ else 0 := by
  show (1 + blk _ : Matrix _ _ R) a b = _
  rw [Matrix.add_apply, Matrix.one_apply]
  congr 1
  simp only [blk, Matrix.of_apply]
  by_cases h1 : a.val < l <;> by_cases h2 : b.val = l <;> simp [h1, h2]

theorem inc_l {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (i : Fin n) (d : Fin m) :
    (inc R n m * M) i d = if e : i.val < m then M ⟨i, e⟩ d else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with e
  · rw [Finset.sum_eq_single ⟨i, e⟩]
    · simp [inc]
    · intro c _ hc
      simp only [inc, Matrix.of_apply]
      rw [if_neg, zero_mul]
      intro x
      exact hc (Fin.ext x.symm)
    · simp
  · refine Finset.sum_eq_zero fun c _ => ?_
    simp only [inc, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro x
    have := c.isLt
    omega

theorem inc_r {m : ℕ} (M : Matrix (Fin n) (Fin m) R) (d : Fin n) (j : Fin n) :
    (M * (inc R n m)ᵀ) d j = if e : j.val < m then M d ⟨j, e⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with e
  · rw [Finset.sum_eq_single ⟨j, e⟩]
    · simp [inc]
    · intro c _ hc
      simp only [inc, Matrix.transpose_apply, Matrix.of_apply]
      rw [if_neg, mul_zero]
      intro x
      exact hc (Fin.ext x.symm)
    · simp
  · refine Finset.sum_eq_zero fun c _ => ?_
    simp only [inc, Matrix.transpose_apply, Matrix.of_apply]
    rw [if_neg, mul_zero]
    intro x
    have := c.isLt
    omega

theorem up_ap {m : ℕ} (h : m ≤ n) (a : GL (Fin m) R) (i j : Fin n) : (up h a).val i j =
    if e : i.val < m ∧ j.val < m then a.val ⟨i, e.1⟩ ⟨j, e.2⟩ else if i = j then 1 else 0 := by
  show (1 + inc R n m * (a.val - 1) * (inc R n m)ᵀ : Matrix _ _ R) i j = _
  rw [Matrix.add_apply, inc_r, Matrix.one_apply]
  by_cases ej : j.val < m
  · rw [dif_pos ej, inc_l]
    by_cases ei : i.val < m
    · rw [dif_pos ei, dif_pos ⟨ei, ej⟩, Matrix.sub_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : ¬ ((⟨i, ei⟩ : Fin m) = ⟨j, ej⟩) := fun x => hij (Fin.ext (Fin.mk.inj x))
        rw [if_neg hij, if_neg hij']; ring
    · rw [dif_neg ei, dif_neg (fun x => ei x.1), add_zero]
  · rw [dif_neg ej, dif_neg (fun x => ej x.2), add_zero]

theorem diagonalGL_mul₄ (t t' : Fin n → Rˣ) : (dg (t * t') : GL (Fin n) R) = dg t * dg t' := by
  apply Units.ext
  rw [Units.val_mul]
  show diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal]
  congr 1

theorem det_diagonalGL₃ (t : Fin n → Rˣ) : GeneralLinearGroup.det (dg t : GL (Fin n) R) = ∏ i, t i := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, Units.coe_prod]
  show (diagonal _).det = _
  rw [det_diagonal]

theorem blockScalar_eq_diagonal (i : ℕ) (z : Rˣ) : (blockScalarDiagonal i z : GL (Fin n) R) = dg fun j => if j.val < i then z else 1 := by
  apply Units.ext
  show diagonal _ = diagonal _
  congr 1
  funext a
  split_ifs with h <;> simp [h]

theorem dg_conj_apply₂ (t : Fin n → Rˣ) (y : GL (Fin n) R) (a b : Fin n) :
    ((dg t)⁻¹ * y * dg t).val a b = ((t a)⁻¹ : Rˣ) * y.val a b * t b := by
  rw [Units.val_mul, Units.val_mul]
  show (diagonal (fun i => ((t i)⁻¹ : Rˣ).val) * y.val * diagonal fun i => (t i).val) a b = _
  rw [mul_diagonal, diagonal_mul]

theorem Zs_dg_conj (l : ℕ) (t : Fin n → Rˣ) (y : GL (Fin n) R) (hy : IsUnipotentTrivialColumns₂ l y) : IsUnipotentTrivialColumns₂ l ((dg t)⁻¹ * y * dg t) := by
  refine ⟨fun a b hb => ?_, fun a b hb hab => ?_⟩
  · rw [dg_conj_apply₂, hy.1 a b hb]
    split_ifs with h
    · subst h; simp
    · simp
  · rw [dg_conj_apply₂, hy.2 a b hb hab]; simp

theorem lastRow_mul₄ (g h : GL (Fin n) R) : lastRow₄ (g * h) = lastRow₄ g ᵥ* h.val := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; funext j; exact j.elim0
  · rw [lastRow_eq_of_pos₃ hn, lastRow_eq_of_pos₃ hn]
    funext j
    rw [Units.val_mul, Matrix.mul_apply]
    simp [Matrix.vecMul, dotProduct]

variable {R' : Type} [CommRing R'] (f : R →+* R')

theorem map_col (l : ℕ) (x : Fin l → R) :
    GeneralLinearGroup.map f (col l x : GL (Fin n) R) = col l (f ∘ x) := by
  apply Units.ext; ext a b
  show f ((col l x : GL (Fin n) R).val a b) = (col l (f ∘ x) : GL (Fin n) R').val a b
  rw [col_ap, col_ap, map_add]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

theorem map_up {m : ℕ} (h : m ≤ n) (a : GL (Fin m) R) :
    GeneralLinearGroup.map f (up h a) = up h (GeneralLinearGroup.map f a) := by
  apply Units.ext; ext i j
  show f ((up h a).val i j) = (up h (GeneralLinearGroup.map f a)).val i j
  rw [up_ap, up_ap]
  by_cases e : i.val < m ∧ j.val < m
  · rw [dif_pos e, dif_pos e]; rfl
  · rw [dif_neg e, dif_neg e]; split_ifs <;> simp

theorem map_diagonalGL₄ (t : Fin n → Rˣ) :
    GeneralLinearGroup.map f (dg t) = dg fun i => Units.map f.toMonoidHom (t i) := by
  apply Units.ext
  show (diagonal _).map f = diagonal _
  rw [Matrix.diagonal_map (map_zero f)]
  rfl

theorem map_g (g : GL (Fin n) R) : lastRow₄ (GeneralLinearGroup.map f g) = f ∘ lastRow₄ g ∧
    (∀ p, sup p (GeneralLinearGroup.map f g) = f (sup p g)) ∧ (∀ p, IsUnipotentFromRow p g → IsUnipotentFromRow p (GeneralLinearGroup.map f g)) ∧
    ∀ p, IsUnipotentTrivialColumns₂ p g → IsUnipotentTrivialColumns₂ p (GeneralLinearGroup.map f g) := by
  refine ⟨?_, fun p => ?_, fun p hg a b ha hb => ?_, fun p hg => ⟨fun a b hb => ?_, fun a b hb hab => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; funext j; exact j.elim0
    · rw [lastRow_eq_of_pos₃ hn, lastRow_eq_of_pos₃ hn]; rfl
  · unfold sup
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rfl
    · simp
  · rw [generalLinearGroup_map_val_apply, hg a b ha hb]; split_ifs <;> simp
  · rw [generalLinearGroup_map_val_apply, hg.1 a b hb]; split_ifs <;> simp
  · rw [generalLinearGroup_map_val_apply, hg.2 a b hb hab, map_zero]

theorem main : DiagonalLastRowMapProperties := by
  intro R _ n
  exact ⟨⟨diagonalGL_mul₄, det_diagonalGL₃, blockScalar_eq_diagonal, fun l t y hy => Zs_dg_conj l t y hy⟩, lastRow_mul₄,
    fun R' _ f => ⟨fun l x => map_col f l x, fun m h a => map_up f h a, map_diagonalGL₄ f, map_g f⟩⟩

end GeneralLinearForms.Proofs₂.MatrixChangeOfRing
