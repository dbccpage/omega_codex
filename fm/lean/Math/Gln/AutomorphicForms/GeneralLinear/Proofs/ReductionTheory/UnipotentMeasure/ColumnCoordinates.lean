import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ChangeOfRing

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMeasureStepAverage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory

section alg
variable {R : Type} [CommRing R] {n l : ℕ}

theorem columnUnipotent_of_succ {y : GL (Fin n) R} (h : IsUnipotentTrivialColumns₂ (l + 1) y) : IsUnipotentTrivialColumns₂ l y :=
  ⟨h.1, fun a b hb hab => h.2 a b (by omega) hab⟩

theorem col_zero (M : MatApi R n) : (col l (0 : Fin l → R) : GL (Fin n) R) = 1 := by
  have h := (M.col l (0 : Fin l → R) 0).2.1
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem col_neg_mul (M : MatApi R n) (x : Fin l → R) : (col l (-x) : GL (Fin n) R) * col l x = 1 := by
  rw [← (M.col l (-x) x).2.1, neg_add_cancel, col_zero M]

theorem col_mul_neg (M : MatApi R n) (x : Fin l → R) : (col l x : GL (Fin n) R) * col l (-x) = 1 := by
  rw [← (M.col l x (-x)).2.1, add_neg_cancel, col_zero M]

def cv (hl : l < n) (g : GL (Fin n) R) : Fin l → R := fun a => g.val ⟨a.val, by omega⟩ ⟨l, hl⟩

theorem columnVector_mul_col (hl : l < n) {y : GL (Fin n) R} (hy : IsUnipotentTrivialColumns₂ (l + 1) y) (x : Fin l → R) :
    cv hl (y * col l x) = x := by
  funext a
  simp only [cv, Units.val_mul, mul_apply]
  rw [Finset.sum_eq_single ⟨a.val, by omega⟩]
  · rw [hy.1 _ _ le_rfl, if_pos rfl, one_mul, GeneralLinearForms.Proofs₂.MatrixChangeOfRing.col_ap]
    have hne : (⟨a.val, by omega⟩ : Fin n) ≠ ⟨l, hl⟩ := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    rw [if_neg hne, dif_pos ⟨a.2, rfl⟩, zero_add]
  · intro c _ hc
    by_cases hcl : c.val < l + 1
    · rw [hy.2 _ c hcl (Ne.symm hc), zero_mul]
    · rw [GeneralLinearForms.Proofs₂.MatrixChangeOfRing.col_ap]
      have h1 : c ≠ ⟨l, hl⟩ := fun e => by rw [e] at hcl; simp at hcl
      rw [if_neg h1, dif_neg (fun h => by omega), add_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

variable (M : MatApi R n) (hl : l < n) (S : Set (Fin l → R)) (B : Set (GL (Fin n) R))
  (hB : ∀ y ∈ B, IsUnipotentTrivialColumns₂ (l + 1) y)
include M hl hB

theorem setOf_mul_col_eq : {g : GL (Fin n) R | ∃ x ∈ S, ∃ y ∈ B, g = y * col l x} =
    {g | cv hl g ∈ S ∧ g * col l (-cv hl g) ∈ B} := by
  ext g
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [columnVector_mul_col hl (hB y hy) x, mul_assoc, col_mul_neg M, mul_one]
    exact ⟨hx, hy⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, h1, _, h2, ?_⟩
    rw [mul_assoc, col_neg_mul M, mul_one]

theorem mul_col_mem_setOf_iff {y : GL (Fin n) R} (hy : IsUnipotentTrivialColumns₂ (l + 1) y) (x : Fin l → R) :
    y * col l x ∈ {g : GL (Fin n) R | ∃ x ∈ S, ∃ y ∈ B, g = y * col l x} ↔ x ∈ S ∧ y ∈ B := by
  rw [setOf_mul_col_eq M hl S B hB]
  simp only [Set.mem_ofPred_eq, columnVector_mul_col hl hy x, mul_assoc, col_mul_neg M, mul_one]

end alg

end GeneralLinearForms.Proofs₂.UnipotentMeasureStepAverage
