import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicIwasawaDecomposition₅
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section gen
variable {R : Type} [CommRing R] {n : ℕ}

theorem lastRow_succ₂ {m : ℕ} (g : GL (Fin (m+1)) R) : lastRow₄ g = g.val (Fin.last m) := by
  unfold lastRow₄ lastEntry
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro b _ hb
    have : b.val ≠ m := fun e => hb (Fin.ext (by simp [e]))
    simp [this]
  · simp

theorem f_one {H : Type} [Group H] (f : H → ℝ) (hf : ∀ g h, f (g * h) = f g + f h) : f 1 = 0 := by
  have := hf 1 1
  rw [one_mul] at this
  linarith

theorem f_pow {H : Type} [Group H] (f : H → ℝ) (hf : ∀ g h, f (g * h) = f g + f h) (g : H) :
    ∀ N : ℕ, f (g ^ N) = N * f g
  | 0 => by simp [f_one f hf]
  | N + 1 => by rw [pow_succ, hf, f_pow f hf g N]; push_cast; ring

theorem f_col (hM : MatApi R n) (f : GL (Fin n) R → ℝ) (hf : ∀ g h, f (g * h) = f g + f h)
    (l : ℕ) (hl : l ≤ n) (x : Fin l → R) : f (RankinSelbergDefinitions.col l x : GL (Fin n) R) = 0 := by
  have h0 : f (RankinSelbergDefinitions.col l (0 : Fin l → R) : GL (Fin n) R) = 0 := by
    have e := (hM.col l 0 0).2.1
    rw [add_zero] at e
    have := congrArg f e
    rw [hf] at this
    linarith
  have e1 := (hM.col l x (-x)).2.1
  rw [add_neg_cancel] at e1
  have e2 := (hM.cj l hl (-1) x).1
  have hv : ((-1 : GL (Fin l) R).val *ᵥ x) = -x := by
    rw [Units.val_neg, Units.val_one, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hv] at e2
  have a1 := congrArg f e1
  have a2 := congrArg f e2
  rw [hf] at a1
  rw [hf, hf] at a2
  linarith

theorem additive_eq_zero_of_columnUnipotent (hM : MatApi R n) (f : GL (Fin n) R → ℝ) (hf : ∀ g h, f (g * h) = f g + f h) :
    ∀ j : ℕ, ∀ y : GL (Fin n) R, IsUnipotentTrivialColumns₂ (n - j) y → f y = 0 := by
  intro j
  induction j with
  | zero =>
    intro y hy
    rw [Nat.sub_zero, (hM.z0 y).2.2.2.1] at hy
    rw [hy]
    exact f_one f hf
  | succ j ih =>
    intro y hy
    by_cases hj : j + 1 ≤ n
    · obtain ⟨x, y', hy', rfl⟩ := hM.zc (n - (j + 1)) y hy
      have : n - (j + 1) + 1 = n - j := by omega
      rw [this] at hy'
      rw [hf, ih y' hy', f_col hM f hf _ (by omega) x]
      simp
    · have : n - (j + 1) = n - j := by omega
      rw [this] at hy
      exact ih y hy

theorem f_uni (hM : MatApi R n) (f : GL (Fin n) R → ℝ) (hf : ∀ g h, f (g * h) = f g + f h)
    (y : GL (Fin n) R) (hy : Uni y) : f y = 0 :=
  additive_eq_zero_of_columnUnipotent hM f hf n y (by rw [Nat.sub_self]; exact (hM.z0 y).2.1.mp hy)

def tl {m : ℕ} (a : Rˣ) : Fin (m + 1) → Rˣ := fun j => if j.val = m then a else 1

theorem diagonalGL_val₈ {m : ℕ} (s : Fin m → Rˣ) : (dg s).val = diagonal fun i => (s i).val := rfl

theorem blockEmbedding_mul_diagonal_comm {m : ℕ} (hM : MatApi R (m + 1)) (b : GL (Fin m) R) (a : Rˣ) :
    up (Nat.le_succ m) b * dg (tl a) = dg (tl a) * up (Nat.le_succ m) b := by
  ext i j
  have e := (hM.up m (Nat.le_succ m) b).2.2.2.2 i j
  rw [Units.val_mul, Units.val_mul, diagonalGL_val₈, Matrix.mul_diagonal, Matrix.diagonal_mul, e]
  have hi := i.isLt
  have hj := j.isLt
  by_cases hij : i = j
  · subst hij; ring
  · have ti : i.val < m ∨ i.val = m := by omega
    have tj : j.val < m ∨ j.val = m := by omega
    rcases ti with hi' | hi' <;> rcases tj with hj' | hj'
    · simp [tl, Nat.ne_of_lt hi', Nat.ne_of_lt hj']
    · rw [dif_neg (fun h => by omega), if_neg hij]; simp
    · rw [dif_neg (fun h => by omega), if_neg hij]; simp
    · exact absurd (Fin.ext (hi'.trans hj'.symm)) hij

theorem blockEmbedding_diagonal_mul_last_eq_diagonal {m : ℕ} (hM : MatApi R (m + 1)) (t : Fin m → Rˣ) (a : Rˣ) :
    up (Nat.le_succ m) (dg t) * dg (tl a) = dg (fun j : Fin (m + 1) => if h : j.val < m then t ⟨j, h⟩ else a) := by
  ext i j
  have e := (hM.up m (Nat.le_succ m) (dg t)).2.2.2.2 i j
  rw [Units.val_mul, diagonalGL_val₈, diagonalGL_val₈, Matrix.mul_diagonal, e, diagonalGL_val₈]
  have hi := i.isLt
  have hj := j.isLt
  by_cases hij : i = j
  · subst hij
    simp only [tl, diagonal_apply_eq]
    split_ifs <;> first | (exfalso; omega) | simp
  · have : ∀ (h1 : i.val < m) (h2 : j.val < m), (⟨i, h1⟩ : Fin m) ≠ ⟨j, h2⟩ := fun h1 h2 e' =>
      hij (Fin.ext (by simpa using congrArg Fin.val e'))
    rw [diagonal_apply_ne _ hij]
    split_ifs with h1
    · rw [diagonal_apply_ne _ (this h1.1 h1.2), zero_mul]
    · simp
end gen
