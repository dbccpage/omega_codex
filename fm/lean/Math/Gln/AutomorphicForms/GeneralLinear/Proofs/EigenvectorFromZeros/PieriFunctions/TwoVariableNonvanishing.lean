import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.PieriFunctions.ProductEigenfunctions

open Matrix MeasureTheory Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwoVariablePieriNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.EigenvectorFromZeros

variable {m : ℕ}

theorem ev0 (hp : GodementJacquet.PieriRecursionHasSolution) (P₂ : MvPolynomial (Fin m ⊕ Fin m) ℂ)
    (h : ∀ l : XX m, peL (L2 m) (Sum.elim (fun i : Fin m => EsL (i.val + 1)) fun i : Fin m => EsR (i.val + 1)) P₂ (fun x => d0 x.1 * d0 x.2) l = 0)
    (β β' : Multiset ℂ) (c1 : β.card = m) (c2 : β'.card = m) (p1 : β.prod ≠ 0) (p2 : β'.prod ≠ 0) :
    MvPolynomial.eval (Sum.elim (fun i : Fin m => β.esymm (i.val + 1)) fun i : Fin m => β'.esymm (i.val + 1)) P₂ = 0 := by
  obtain ⟨t, ht, t0⟩ := hp m β c1 p1
  obtain ⟨t', ht', t0'⟩ := hp m β' c2 p2
  set T : XX m → ℂ := fun μ => t μ.1 * t' μ.2 with hT
  set x : Fin m ⊕ Fin m → ℂ := Sum.elim (fun i : Fin m => β.esymm (i.val + 1)) fun i : Fin m => β'.esymm (i.val + 1) with hx
  set e : Fin m ⊕ Fin m → (XX m → ℂ) → XX m → ℂ := Sum.elim (fun i : Fin m => EsL (i.val + 1)) fun i : Fin m => EsR (i.val + 1) with he
  have hE : ∀ j, Eig T (e j) (x j) := by
    rintro (i | i)
    · exact eigen_esymm_left_of_pieri ht _ i.2
    · exact eigen_esymm_right_of_pieri ht' _ i.2
  set δ : XX m →₀ ℂ := Finsupp.single (0, 0) 1 with hδ
  have δe : ⇑δ = fun x : XX m => d0 x.1 * d0 x.2 := by
    funext y
    rw [hδ, Finsupp.single_apply]
    unfold d0
    by_cases h1 : y.1 = 0 <;> by_cases h2 : y.2 = 0
    · rw [if_pos (Prod.ext h1.symm h2.symm), if_pos h1, if_pos h2, mul_one]
    · rw [if_neg (fun e => h2 (congrArg Prod.snd e).symm), if_neg h2, mul_zero]
    · rw [if_neg (fun e => h1 (congrArg Prod.fst e).symm), if_neg h1, zero_mul]
    · rw [if_neg (fun e => h1 (congrArg Prod.fst e).symm), if_neg h1, zero_mul]
  have δd : Dom δ := by
    intro μ hμ
    rw [hδ, Finsupp.single_apply] at hμ
    split_ifs at hμ with h1
    · rw [← h1]; exact ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
    · exact absurd rfl hμ
  have δl : Lam T δ = 1 := by
    rw [hδ, Lam, Finsupp.linearCombination_single, hT]; simp [t0, t0']
  choose s s1 _ s3 using fun n : Fin m ⊕ Fin m →₀ ℕ => eig_fold e x hE n (L2 m) δ δd
  have z : ∑ n ∈ P₂.support, P₂.coeff n • s n = 0 := by
    ext l
    rw [Finsupp.finsetSum_apply, Finsupp.zero_apply, ← h l]
    unfold peL
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, s1, δe]
  have z2 := congrArg (Lam T) z
  rw [map_sum, map_zero] at z2
  rw [MvPolynomial.eval_eq', ← z2]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, s3, δl, mul_one, smul_eq_mul]
  congr 1

theorem ex_b (y : Fin m → ℂ) (hy : ∀ i : Fin m, i.val + 1 = m → y i ≠ 0) :
    ∃ β : Multiset ℂ, β.card = m ∧ β.prod ≠ 0 ∧ ∀ i : Fin m, β.esymm (i.val + 1) = y i := by
  obtain ⟨β, c, hβ⟩ := GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.ex_esymm m (fun j => if h : 0 < j ∧ j - 1 < m then y ⟨j - 1, h.2⟩ else 1) (by simp)
  have e : ∀ i : Fin m, β.esymm (i.val + 1) = y i := fun i => by
    rw [hβ _ i.2, dif_pos ⟨Nat.succ_pos _, by simp⟩]; rfl
  refine ⟨β, c, ?_, e⟩
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0, Multiset.card_eq_zero] at c
    rw [c]; simp
  · have h1 : β.esymm (Multiset.card β) = β.prod := by
      rw [Multiset.esymm, Multiset.powersetCard_self]; simp
    rw [← h1, c]
    have := e ⟨m - 1, by omega⟩
    simp only at this
    rw [show m - 1 + 1 = m by omega] at this
    rw [this]
    exact hy _ (by simp; omega)

theorem main : GodementJacquet.PieriRecursionHasSolution → St_p2n := by
  intro hp m P₂ hP
  by_contra hcon
  push Not at hcon
  apply hP
  have key : ∀ x : Fin m ⊕ Fin m → ℂ, (∀ i : Fin m, i.val + 1 = m → x (Sum.inl i) ≠ 0 ∧ x (Sum.inr i) ≠ 0) → MvPolynomial.eval x P₂ = 0 := by
    intro x hx
    obtain ⟨β, c1, p1, e1⟩ := ex_b (fun i => x (Sum.inl i)) fun i hi => (hx i hi).1
    obtain ⟨β', c2, p2, e2⟩ := ex_b (fun i => x (Sum.inr i)) fun i hi => (hx i hi).2
    have := ev0 hp P₂ hcon β β' c1 c2 p1 p2
    convert this using 3
    funext j
    rcases j with i | i
    · exact (e1 i).symm
    · exact (e2 i).symm
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · refine MvPolynomial.funext fun x => ?_
    rw [map_zero]
    exact key x fun i => absurd i.2 (by omega)
  · have : P₂ * (MvPolynomial.X (Sum.inl ⟨m - 1, by omega⟩) * MvPolynomial.X (Sum.inr ⟨m - 1, by omega⟩)) = 0 := by
      refine MvPolynomial.funext fun x => ?_
      rw [map_zero, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
      by_cases h1 : x (Sum.inl ⟨m - 1, by omega⟩) = 0
      · rw [h1]; simp
      by_cases h2 : x (Sum.inr ⟨m - 1, by omega⟩) = 0
      · rw [h2]; simp
      rw [key x fun i hi => ?_, zero_mul]
      have : i = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; exact ⟨h1, h2⟩
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h <;> exact absurd h (MvPolynomial.X_ne_zero _)

end GeneralLinearForms.Proofs₂.TwoVariablePieriNonvanishing
