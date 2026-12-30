import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.UnipotentRadical.RaisingMatrices

set_option linter.unusedSimpArgs false

open Matrix
open scoped Classical symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

variable {d : Bool}

section
variable (H : Rel R n)
include H

theorem f_row (i : Fin n) : fM R i (oo n) = Pi.single (ix n {i}) 1 := by
  have := H.vacuumVectorRelations.2.2 {i}
  simpa [pr] using this
theorem fM_mul_fM_oo_eq_single_pair (a b : Fin n) (hab : a < b) : (fM R a * fM R b) (oo n) = Pi.single (ix n {a, b}) 1 := by
  have := H.vacuumVectorRelations.2.2 {a, b}
  have hs : ({a, b} : Finset (Fin n)).sort (· ≤ ·) = [a, b] := by
    rw [Finset.sort_insert (· ≤ ·) (by simpa using hab.le) (by simpa using hab.ne), Finset.sort_singleton]
  simpa [pr, hs] using this

theorem fM_mul_fM_oo_ix_pair_eq_ite (β : RadicalRoot d n) (a b : Fin n) (hab : a < b) :
    (fM R β.1.1 * fM R β.1.2) (oo n) (ix n {a, b}) = if β.1 = (a, b) then 1 else 0 := by
  obtain ⟨⟨p, q⟩, hpq⟩ := β
  rcases hpq with hpq | ⟨hpq, -⟩
  · simp only at hpq ⊢
    rw [fM_mul_fM_oo_eq_single_pair H p q hpq, Pi.single_apply]
    suffices hiff : ((ix n) {a, b} = (ix n) {p, q}) ↔ (p, q) = (a, b) by simp only [hiff]
    rw [(ix n).injective.eq_iff, Prod.mk.injEq]
    constructor
    · intro h
      have h1 : p ∈ ({a, b} : Finset (Fin n)) := by rw [h]; simp
      have h2 : q ∈ ({a, b} : Finset (Fin n)) := by rw [h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd hpq (lt_irrefl _)
      · exact ⟨rfl, rfl⟩
      · exact absurd hpq hab.not_gt
      · exact absurd hpq (lt_irrefl _)
    · rintro ⟨rfl, rfl⟩; rfl
  · simp only at hpq ⊢
    subst hpq
    rw [(H.ff p p).2, if_neg]
    · rfl
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact lt_irrefl _ hab

theorem lc_fM_mul_pM_oo_ix (s : Fin n → R) (J : Finset (Fin n)) :
    (lc (fM R) s * pM R n) (oo n) (ix n J) = (∑ i, s i * if J = {i} then 1 else 0) * (-1) ^ J.card := by
  unfold pM
  rw [Matrix.mul_diagonal, Equiv.symm_apply_apply]
  congr 1
  simp only [lc, Matrix.sum_apply, Matrix.smul_apply, f_row H, Pi.single_apply, (ix n).injective.eq_iff, smul_eq_mul]

theorem NB_oo_oo_eq_one_and_NB_oo_ix_pair (x : RadicalRoot d n → R) : UnipotentElementMatrix x (oo n) (oo n) = 1 ∧ ∀ α, UnipotentElementMatrix x (oo n) (ix n {α.1.1, α.1.2}) = x α := by
  have hS : ∀ J, SL x Finset.univ.toList (oo n) (ix n J) = ∑ β, x β * (fM R β.1.1 * fM R β.1.2) (oo n) (ix n J) := by
    intro J
    simp only [SL, Finset.sum_map_toList, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  constructor
  · rw [NB_oo_ix_eq_of_card_lt_three x ∅ (by simp), (Up_SL x _).app ∅ ∅ (by simp), lc_fM_mul_pM_oo_ix H]
    simp [Finset.singleton_ne_empty, eq_comm]
  · rintro ⟨⟨a, b⟩, hab | ⟨hab, hd⟩⟩
    · simp only at hab ⊢
      have hc : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab.ne
      rw [NB_oo_ix_eq_of_card_lt_three x _ (by omega), lc_fM_mul_pM_oo_ix H, hS, Matrix.one_apply_ne (fun e => by
        have := (ix n).injective e
        rw [← this] at hc; simp at hc)]
      have h0 : ∀ i : Fin n, ({a, b} : Finset (Fin n)) ≠ {i} := by
        intro i e; rw [e] at hc; simp at hc
      simp only [h0, if_false, mul_zero, Finset.sum_const_zero, zero_mul, sub_zero, zero_add, fM_mul_fM_oo_ix_pair_eq_ite H _ a b hab]
      rw [Finset.sum_eq_single ⟨(a, b), Or.inl hab⟩]
      · simp
      · intro β _ hβ
        rw [if_neg (fun e => hβ (Subtype.ext e)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only at hab ⊢
      subst hab
      rw [Finset.pair_eq_singleton, NB_oo_ix_eq_of_card_lt_three x _ (by simp), lc_fM_mul_pM_oo_ix H, (Up_SL x _).app ∅ {a} (by simp),
        Matrix.one_apply_ne (fun e => by
          have := (ix n).injective e
          exact Finset.singleton_ne_empty a this.symm)]
      simp [Finset.singleton_inj, sh, hd]
end

end GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
