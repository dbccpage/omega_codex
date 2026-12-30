import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.Statement

namespace CellEstimates.HeckeCongruences
open Finset Matrix

lemma isUpperUnitriangularMatrix_elem {𝔸 : Type} [CommRing 𝔸] {n : ℕ} {p q : Fin n} (h : p < q) (y : 𝔸) :
    IsUpperUnitriangularMatrix (1 + Matrix.single p q y) := by
  constructor
  · intro i
    rw [Matrix.add_apply, Matrix.single_apply_of_ne, Matrix.one_apply_eq, add_zero]
    rintro ⟨rfl, rfl⟩; exact lt_irrefl _ h
  · intro i j hij
    rw [Matrix.add_apply, Matrix.single_apply_of_ne, Matrix.one_apply_ne hij.ne', add_zero]
    rintro ⟨rfl, rfl⟩; exact lt_asymm h hij

lemma super_elem {𝔸 : Type} [CommRing 𝔸] {n : ℕ} (p q : Fin (n + 1)) (y : 𝔸) :
    ∑ i : Fin n, (1 + Matrix.single p q y : Matrix _ _ 𝔸) i.castSucc i.succ =
      if (p : ℕ) + 1 = q then y else 0 := by
  have h1 : ∀ i : Fin n, (1 + Matrix.single p q y : Matrix _ _ 𝔸) i.castSucc i.succ =
      if p = i.castSucc ∧ q = i.succ then y else 0 := by
    intro i
    rw [Matrix.add_apply, Matrix.one_apply_ne (Fin.castSucc_lt_succ).ne, zero_add]; rfl
  simp_rw [h1]
  split_ifs with h
  · have hp : (p : ℕ) < n := by have := q.2; omega
    rw [sum_eq_single (⟨p, hp⟩ : Fin n)]
    · rw [if_pos]; exact ⟨Fin.ext rfl, Fin.ext h.symm⟩
    · intro b _ hb; rw [if_neg]; rintro ⟨h1, -⟩; exact hb (Fin.ext (by simp [h1]))
    · simp
  · refine sum_eq_zero fun i _ => if_neg ?_
    rintro ⟨rfl, rfl⟩; simp at h

theorem lemma51 : RelevantDoubleCosetMirabolic := by
  intro F 𝔸 _ _ _ ψ hψ n w t ht a ha hlast H
  have hent : ∀ i j, a i j = if w i = j then t j else 0 := by
    intro i j
    rw [ha, Matrix.mul_diagonal]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hx : ∀ x : F, (∀ y : 𝔸, ψ (algebraMap F 𝔸 x * y) = 1) → x = 0 := by
    intro x h; by_contra hx; apply hψ; ext y
    have := h (algebraMap F 𝔸 x⁻¹ * y)
    rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ hx, map_one, one_mul] at this
  have step : ∀ p q : Fin (n + 1), (p : ℕ) + 1 = q → w p < w q →
      (w p : ℕ) + 1 = w q ∧ t (w p) = t (w q) := by
    intro p q hpq hw
    have key : ∀ y : 𝔸, ψ (algebraMap F 𝔸 (t (w p) / t (w q)) * y) =
        ψ (if (w p : ℕ) + 1 = w q then y else 0) := by
      intro y
      have := H _ _ (isUpperUnitriangularMatrix_elem hw y)
        (isUpperUnitriangularMatrix_elem (p := p) (q := q) (by rw [Fin.lt_def]; omega)
          (algebraMap F 𝔸 (t (w p) / t (w q)) * y)) (by
        rw [mul_add, add_mul, mul_one, one_mul, add_right_inj]
        ext i j
        by_cases hj : j = w q
        · subst hj
          rw [Matrix.mul_single_apply_same, Matrix.map_apply, hent]
          by_cases hi : i = p
          · subst hi
            rw [Matrix.single_mul_apply_same, Matrix.map_apply, hent, if_pos rfl, if_pos rfl,
              mul_right_comm, ← map_mul, div_mul_cancel₀ _ (ht _)]
          · rw [Matrix.single_mul_apply_of_ne (h := hi), if_neg (by simpa using hi)]; simp
        · rw [Matrix.mul_single_apply_of_ne (hbj := hj)]
          by_cases hi : i = p
          · subst hi
            rw [Matrix.single_mul_apply_same, Matrix.map_apply, hent, if_neg (Ne.symm hj)]; simp
          · rw [Matrix.single_mul_apply_of_ne (h := hi)])
      rwa [super_elem, super_elem, if_pos hpq] at this
    by_cases hc : (w p : ℕ) + 1 = w q
    · refine ⟨hc, ?_⟩
      have := hx (t (w p) / t (w q) - 1) fun y => by
        rw [map_sub, sub_mul, map_one, one_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, key,
          if_pos hc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      exact (div_eq_one_iff_eq (ht _)).mp (sub_eq_zero.mp this)
    · exfalso
      have := hx (t (w p) / t (w q)) fun y => by rw [key, if_neg hc, AddChar.map_zero_eq_one]
      exact div_ne_zero (ht _) (ht _) this
  have hl := hlast (Fin.last n)
  rw [hent, if_pos rfl] at hl
  have hl1 : w (Fin.last n) = Fin.last n := by
    by_contra h; rw [if_neg h] at hl; exact zero_ne_one hl
  rw [if_pos hl1] at hl
  have main : ∀ k : ℕ, ∀ i : Fin (n + 1), n ≤ i + k → w i = i ∧ t i = 1 := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have : i = Fin.last n := Fin.ext (by have := i.2; simp; omega)
      exact this ▸ ⟨hl1, hl⟩
    | succ k ih =>
      intro i hi
      by_cases hk : n ≤ i + k
      · exact ih i hk
      · let q : Fin (n + 1) := ⟨i + 1, by omega⟩
        obtain ⟨hq1, hq2⟩ := ih q (by simp only [q]; omega)
        have hlt : w i < w q := by
          rw [hq1]; by_contra hc
          have h1 : (i : ℕ) + 1 ≤ w i := not_lt.mp hc
          have := w.injective (ih (w i) (by omega)).1
          rw [this] at h1; omega
        obtain ⟨h1, h2⟩ := step i q rfl hlt
        rw [hq1] at h1 h2
        have : w i = i := Fin.ext (by simp only [q] at h1; omega)
        exact ⟨this, by rw [this] at h2; rw [h2, hq2]⟩
  ext i j
  rw [hent, (main n i (by omega)).1, (main n j (by omega)).2, Matrix.one_apply]

end CellEstimates.HeckeCongruences
