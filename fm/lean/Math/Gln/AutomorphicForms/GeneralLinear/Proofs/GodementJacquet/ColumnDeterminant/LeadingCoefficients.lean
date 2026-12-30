import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ColumnDeterminant.ProductCoefficients

open Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ColumnDeterminantCoefficients

variable {R : Type} [Ring R] {n : ℕ}

theorem prod_add_ite_eq_sum_coeff_mul_pow (p : Fin n → Prop) (x : Fin n → R) (c : R) (hc : ∀ a, Commute a c) :
    ((List.finRange n).map fun b => x b + if p b then c else 0).prod =
      ∑ i ∈ Finset.range (n + 1), (OrderedFactorProduct p x).coeff i * c ^ (n - i) := by
  have := hom p x (List.finRange n) c hc
  rwa [List.length_finRange] at this

theorem fix1 (σ : Equiv.Perm (Fin n)) (a : Fin n) (h : ∀ b, b ≠ a → σ b = b) : σ = 1 := by
  refine Equiv.ext fun b => ?_
  by_cases hb : b = a
  · subst hb
    by_contra hne
    exact hne (σ.injective (h _ hne))
  · exact h b hb

theorem fix2 (σ : Equiv.Perm (Fin n)) {a c : Fin n} (hac : a ≠ c) (h : ∀ b, b ≠ a → b ≠ c → σ b = b) :
    σ = 1 ∨ σ = Equiv.swap a c := by
  have key : ∀ z, σ z = a ∨ σ z = c ∨ σ z = z := fun z => by
    by_cases h1 : σ z = a
    · exact Or.inl h1
    · by_cases h2 : σ z = c
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (σ.injective (h _ h1 h2)))
  by_cases ha : σ a = a
  · left
    have hc : σ c = c := by
      rcases key c with h1 | h1 | h1
      · exact absurd (σ.injective (h1.trans ha.symm)) hac.symm
      · exact h1
      · exact h1
    refine Equiv.ext fun b => ?_
    by_cases h1 : b = a
    · rw [h1]; exact ha
    · by_cases h2 : b = c
      · rw [h2]; exact hc
      · exact h b h1 h2
  · right
    have ha' : σ a = c := by
      rcases key a with h1 | h1 | h1
      · exact absurd h1 ha
      · exact h1
      · exact absurd h1 ha
    have hc : σ c = a := by
      rcases key c with h1 | h1 | h1
      · exact h1
      · exact absurd (σ.injective (h1.trans ha'.symm)) hac.symm
      · exact absurd (σ.injective (h1.trans ha'.symm)) hac.symm
    refine Equiv.ext fun b => ?_
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; exact ha'
    · rw [h2]; exact hc
    · exact h b h1 h2

def ColumnDeterminantCoeff (A : Fin n → Fin n → R) (i : ℕ) : R :=
  ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • (OrderedFactorProduct (fun b => σ b = b) (fun b => A (σ b) b)).coeff i

theorem T0 (A : Fin n → Fin n → R) : ColumnDeterminantCoeff A 0 = 1 := by
  unfold ColumnDeterminantCoeff
  rw [Finset.sum_eq_single 1]
  · simp [c0]
  · intro σ _ hσ
    rw [c0, if_neg (fun h : ∀ b, σ b = b => hσ (Equiv.ext h)), smul_zero]
  · simp

theorem T1 (A : Fin n → Fin n → R) : ColumnDeterminantCoeff A 1 = ∑ a, A a a := by
  unfold ColumnDeterminantCoeff
  rw [Finset.sum_eq_single 1]
  · simp [c1]
  · intro σ _ hσ
    rw [c1, Finset.sum_eq_zero, smul_zero]
    intro a _
    exact if_neg (fun h => hσ (fix1 σ a h))
  · simp

theorem T2 (A : Fin n → Fin n → R) : ColumnDeterminantCoeff A 2 = ∑ a, ∑ b with a < b, (A a a * A b b - A b a * A a b) := by
  unfold ColumnDeterminantCoeff
  simp only [c2, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hac : a < c
  · rw [if_pos hac, Finset.sum_eq_add 1 (Equiv.swap a c)]
    · rw [if_pos ⟨hac, fun b _ _ => rfl⟩, if_pos ⟨hac, fun b h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2⟩,
        Equiv.Perm.sign_one, Equiv.Perm.sign_swap hac.ne, Equiv.swap_apply_left, Equiv.swap_apply_right]
      simp [sub_eq_add_neg]
    · intro h
      have := congrArg (fun τ : Equiv.Perm (Fin n) => τ a) h
      simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left] at this
      exact hac.ne this
    · intro σ _ hσ
      rw [if_neg, smul_zero]
      rintro ⟨-, h⟩
      rcases fix2 σ hac.ne h with e | e
      · exact hσ.1 e
      · exact hσ.2 e
    · simp
    · simp
  · rw [if_neg hac]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [if_neg (fun h => hac h.1), smul_zero]

theorem main : ColumnDeterminantCoefficients₂ := by
  intro R _ _ n E A hA
  refine ⟨ColumnDeterminantCoeff A, fun u => ?_, T0 A, T1 A, T2 A⟩
  have hc : ∀ a : R, Commute a (algebraMap ℂ R u) := fun a => (Algebra.commutes u a).symm
  unfold capelliDeterminant ColumnDeterminantCoeff
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := prod_add_ite_eq_sum_coeff_mul_pow (fun b => σ b = b) (fun b => A (σ b) b) (algebraMap ℂ R u) hc
  refine (congrArg (fun z => (σ.sign : ℤ) • z) ((congrArg List.prod (List.map_congr_left fun b _ => ?_)).trans h)).trans ?_
  · rw [hA]
    split_ifs with h1
    · rw [add_sub_assoc, map_add]; abel
    · simp
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow, ← Algebra.commutes, ← Algebra.smul_def, smul_comm]

end GeneralLinearForms.GodementJacquet.ColumnDeterminantCoefficients
