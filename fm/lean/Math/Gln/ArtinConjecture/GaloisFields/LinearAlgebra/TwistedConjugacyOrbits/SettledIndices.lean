import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.TwistedConjugacyOrbits.RankOneStep
set_option autoImplicit false
open Matrix ArtinGalois.KA
noncomputable section
namespace ArtinGaloisProofs.ka1
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

def Settled (s : Matrix (Fin N) (Fin N) k) (j : Fin N) : Prop :=
  ∃ l, (∀ x, s j x ≠ 0 ↔ x = l) ∧ (∀ r, s r l ≠ 0 ↔ r = j)

lemma row_sum {s : Matrix (Fin N) (Fin N) k} {j l : Fin N} (h : ∀ x, s j x ≠ 0 ↔ x = l) (f : Fin N → k) :
    ∑ x, s j x * f x = s j l * f l := by
  rw [Finset.sum_eq_single l]
  · intro x _ hx
    have : s j x = 0 := by by_contra h'; exact hx ((h x).1 h')
    simp [this]
  · simp

lemma col_sum {s : Matrix (Fin N) (Fin N) k} {j l : Fin N} (h : ∀ r, s r l ≠ 0 ↔ r = j) (f : Fin N → k) :
    ∑ x, f x * s x l = f j * s j l := by
  rw [Finset.sum_eq_single j]
  · intro x _ hx
    have : s x l = 0 := by by_contra h'; exact hx ((h x).1 h')
    simp [this]
  · simp

lemma sum_mul_conj_entry_eq_ite (c : Conj F k) {s : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) (u v : Fin N) :
    ∑ x, s u x * c.σ (s x v) = if u = v then 1 else 0 := by
  have := congrFun (congrFun hs u) v
  simpa [Matrix.mul_apply, bar, Matrix.map_apply, Matrix.one_apply] using this

lemma sum_conj_mul_entry_eq_ite (c : Conj F k) {s : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) (u v : Fin N) :
    ∑ x, c.σ (s u x) * s x v = if u = v then 1 else 0 := by
  have hs' : bar c s * s = 1 := mul_eq_one_comm.mp hs
  have := congrFun (congrFun hs' u) v
  simpa [Matrix.mul_apply, bar, Matrix.map_apply, Matrix.one_apply] using this

lemma partner (c : Conj F k) {s : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) {j l : Fin N}
    (h1 : ∀ x, s j x ≠ 0 ↔ x = l) (h2 : ∀ r, s r l ≠ 0 ↔ r = j) :
    (∀ x, s l x ≠ 0 ↔ x = j) ∧ (∀ r, s r j ≠ 0 ↔ r = l) := by
  constructor
  · intro x
    have e := sum_mul_conj_entry_eq_ite c hs j x
    rw [row_sum h1] at e
    constructor
    · intro hx; by_contra hne
      rw [if_neg (Ne.symm hne)] at e
      rcases mul_eq_zero.mp e with h | h
      · exact (h1 l).2 rfl h
      · exact hx (by simpa using h)
    · rintro rfl; intro h0
      rw [if_pos rfl, h0, map_zero, mul_zero] at e; exact zero_ne_one e
  · intro r
    have e := sum_conj_mul_entry_eq_ite c hs r l
    rw [col_sum h2] at e
    constructor
    · intro hr; by_contra hne
      rw [if_neg hne] at e
      rcases mul_eq_zero.mp e with h | h
      · exact hr (by simpa using h)
      · exact (h1 l).2 rfl h
    · rintro rfl; intro h0
      rw [if_pos rfl, h0, map_zero, zero_mul] at e; exact zero_ne_one e

lemma zero_of_settled_col (c : Conj F k) {s : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) {q i : Fin N}
    (hq : Settled s q) (hi : ¬ Settled s i) : s i q = 0 := by
  obtain ⟨l, h1, h2⟩ := hq
  obtain ⟨h3, h4⟩ := partner c hs h1 h2
  by_contra h
  have e := (h4 i).1 h
  subst e
  exact hi ⟨q, h3, h4⟩

lemma zero_of_settled_row (c : Conj F k) {s : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) {h p : Fin N}
    (hh : Settled s h) (hp : ¬ Settled s p) : s h p = 0 := by
  obtain ⟨l, h1, h2⟩ := hh
  obtain ⟨h3, h4⟩ := partner c hs h1 h2
  by_contra hne
  have e := (h1 p).1 hne
  subst e
  exact hp ⟨h, h3, h4⟩

lemma settled_rankOne_twistedConj (c : Conj F k) {s : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) (a b : Fin N → k)
    (hab : ∀ x, Settled s x → a x = 0 ∧ b x = 0) {j : Fin N} (hj : Settled s j) :
    Settled ((1 - vecMulVec a b) * s * bar c (1 + vecMulVec a b)) j := by
  obtain ⟨l, h1, h2⟩ := hj
  have hl : Settled s l := ⟨j, (partner c hs h1 h2).1, (partner c hs h1 h2).2⟩
  have hrow : ∀ x, ((1 - vecMulVec a b) * s * bar c (1 + vecMulVec a b) : Matrix (Fin N) (Fin N) k) j x
      = s j x := by
    intro x
    rw [rankOne_twistedConj_apply, row_sum h1, (hab j ⟨l, h1, h2⟩).1, (hab l hl).1]
    simp
  have hcol : ∀ r, ((1 - vecMulVec a b) * s * bar c (1 + vecMulVec a b) : Matrix (Fin N) (Fin N) k) r l
      = s r l := by
    intro r
    rw [rankOne_twistedConj_apply, col_sum h2, (hab j ⟨l, h1, h2⟩).2, (hab l hl).2]
    simp
  exact ⟨l, fun x => by rw [hrow x]; exact h1 x, fun r => by rw [hcol r]; exact h2 r⟩

end ArtinGaloisProofs.ka1
