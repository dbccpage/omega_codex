import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.UnipotentReduction
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix Classical
open AutomorphyLiftingStatement ArtinGalois.Lift Polynomial
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section count
variable {p : ℕ} [Fact p.Prime]

theorem rd_zero_eq_zero : rd (0 : Ql p) = 0 := by exact_mod_cast padicResidue_natCast₂ (p := p) 0
theorem rd_one_eq_one : rd (1 : Ql p) = 1 := by exact_mod_cast padicResidue_natCast₂ (p := p) 1

def pm {K : Type} [Field K] (π : Fin p ≃ Fin p) : Matrix (Fin p) (Fin p) K := Matrix.of fun i j => if π i = j then 1 else 0
def qm {K : Type} [Field K] (π : Fin p ≃ Fin p) : Matrix (Fin p) (Fin p) K := Matrix.of fun i j => if i = π j then 1 else 0

theorem permMatrix_conj_apply₄ {K : Type} [Field K] (π : Fin p ≃ Fin p) (M : Matrix (Fin p) (Fin p) K) (i j : Fin p) :
    (pm π * M * qm π : Matrix (Fin p) (Fin p) K) i j = M (π i) (π j) := by
  simp [pm, qm, Matrix.mul_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem pm_mul_qm_eq_one {K : Type} [Field K] (π : Fin p ≃ Fin p) : pm π * qm π = (1 : Matrix (Fin p) (Fin p) K) := by
  ext i j
  rw [show (pm π * qm π : Matrix (Fin p) (Fin p) K) = pm π * 1 * qm π by rw [Matrix.mul_one], permMatrix_conj_apply₄]
  by_cases h : i = j
  · subst h; simp
  · rw [Matrix.one_apply_ne (fun e => h (π.injective e)), Matrix.one_apply_ne h]

theorem two_ne_kl (hp2 : p ≠ 2) : (2 : kl p) ≠ 0 := by
  haveI : CharP (kl p) p := charP_kl
  intro h
  have := (CharP.cast_eq_zero_iff (kl p) p 2).1 (by exact_mod_cast h)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)

theorem neg_one_ne_one_kl (hp2 : p ≠ 2) : (-1 : kl p) ≠ 1 := fun h =>
  two_ne_kl hp2 (by linear_combination -h)

theorem signMatrix_neg_one_apply_diag {A : Type} [CommRing A] (i : Fin p) :
    sg p A (-1) i i = if (i : ℕ) ≤ p / 2 then 1 else -1 := by
  simp [sg, Matrix.diagonal_apply_eq]

theorem count_eps (hp2 : p ≠ 2) (ε : Fin p → Ql p) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (h : (rdM (Matrix.diagonal ε)).charpoly = (sg p (kl p) (-1)).charpoly) :
    ∃ π : Fin p ≃ Fin p, ∀ i, ε (π i) = sg p (Ql p) (-1) i i := by
  have hrd : rdM (Matrix.diagonal ε) = Matrix.diagonal fun i => rd (ε i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [rdM]
    · simp [rdM, Matrix.diagonal_apply_ne _ hij, rd_zero_eq_zero]
  have hsg : sg p (kl p) (-1) = Matrix.diagonal fun i : Fin p => if (i : ℕ) ≤ p / 2 then (1 : kl p) else -1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; rw [signMatrix_neg_one_apply_diag, Matrix.diagonal_apply_eq]
    · simp [sg, Matrix.diagonal_apply_ne _ hij]
  rw [hrd, hsg, Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at h
  have e1 : ∏ i, (X - C (rd (ε i))) = ((Finset.univ.val.map fun i => rd (ε i)).map fun a => X - C a).prod := by
    rw [Multiset.map_map]; rfl
  have e2 : ∏ i : Fin p, (X - C (if (i : ℕ) ≤ p / 2 then (1 : kl p) else -1)) =
      ((Finset.univ.val.map fun i : Fin p => if (i : ℕ) ≤ p / 2 then (1 : kl p) else -1).map fun a => X - C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [e1, e2] at h
  have hroots := congrArg Polynomial.roots h
  rw [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at hroots
  have hc := congrArg (Multiset.count (1 : kl p)) hroots
  rw [Multiset.count_map, Multiset.count_map] at hc
  have hrd1 : ∀ i, (1 : kl p) = rd (ε i) ↔ ε i = 1 := fun i => by
    rcases hε i with e | e
    · simp [e, rd_one_eq_one]
    · rw [e, show rd (-1 : Ql p) = -1 by exact_mod_cast rd_intCast_eq (p := p) (-1)]
      constructor
      · intro h'; exact absurd h'.symm (neg_one_ne_one_kl hp2)
      · intro h'; exact absurd h' (by norm_num)
  have hsg1 : ∀ i : Fin p, (1 : kl p) = (if (i : ℕ) ≤ p / 2 then (1 : kl p) else -1) ↔ (i : ℕ) ≤ p / 2 :=
    fun i => by
      by_cases hi : (i : ℕ) ≤ p / 2
      · simp [hi]
      · simp only [hi, if_false, iff_false]; exact fun h' => neg_one_ne_one_kl hp2 h'.symm
  simp only [hrd1, hsg1] at hc
  have hcard : Fintype.card {i : Fin p // (i : ℕ) ≤ p / 2} = Fintype.card {i : Fin p // ε i = 1} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def, Finset.filter_val,
      Finset.filter_val]
    exact hc.symm
  have hcard' : Fintype.card {i : Fin p // ¬ (i : ℕ) ≤ p / 2} = Fintype.card {i : Fin p // ¬ ε i = 1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard]
  let e₁ := Fintype.equivOfCardEq hcard
  let e₂ := Fintype.equivOfCardEq hcard'
  let π : Fin p ≃ Fin p := (Equiv.sumCompl (fun i : Fin p => (i : ℕ) ≤ p / 2)).symm.trans
    ((e₁.sumCongr e₂).trans (Equiv.sumCompl fun i => ε i = 1))
  refine ⟨π, fun i => ?_⟩
  rw [signMatrix_neg_one_apply_diag]
  by_cases hi : (i : ℕ) ≤ p / 2
  · rw [if_pos hi]
    have hπ : π i = e₁ ⟨i, hi⟩ := by
      show (Equiv.sumCompl fun i => ε i = 1) ((e₁.sumCongr e₂) ((Equiv.sumCompl fun i : Fin p => (i : ℕ) ≤ p / 2).symm i)) = _
      rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin p => (i : ℕ) ≤ p / 2) (a := i) hi]; rfl
    rw [hπ]; exact (e₁ ⟨i, hi⟩).2
  · rw [if_neg hi]
    have hπ : π i = e₂ ⟨i, hi⟩ := by
      show (Equiv.sumCompl fun i => ε i = 1) ((e₁.sumCongr e₂) ((Equiv.sumCompl fun i : Fin p => (i : ℕ) ≤ p / 2).symm i)) = _
      rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin p => (i : ℕ) ≤ p / 2) (a := i) hi]; rfl
    rw [hπ]; exact (hε _).resolve_left (e₂ ⟨i, hi⟩).2
end count
end ArtinGaloisProofs.SchurConjugationElimination
