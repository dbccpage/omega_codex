import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.MatrixComplexes
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdempotentComplexCone

section contr
variable {R : Type} [CommRing R] {c : ℕ → Type} [∀ n, Fintype (c n)]

theorem col_lift {a b e : Type} [Fintype a] (D : Matrix b a R)
    (M : Matrix b e R) (h : ∀ x : e, ∃ y : a → R, D *ᵥ y = fun r => M r x) :
    ∃ T : Matrix a e R, D * T = M := by
  choose y hy using h
  refine ⟨Matrix.of fun k x => y x k, ?_⟩
  ext r x
  have := congrFun (hy x) r
  simp only [Matrix.mulVec, dotProduct] at this
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact this

theorem col_zero {a e : Type} (M : Matrix a e R)
    (h : ∀ x : e, (fun r => M r x) = 0) : M = 0 := by
  ext r x
  exact congrFun (h x) r

theorem mul_col {a b e : Type} [Fintype a] (D : Matrix b a R) (M : Matrix a e R) (x : e) :
    D *ᵥ (fun r => M r x) = fun r => (D * M) r x := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]

variable (d : ∀ n, Matrix (c (n + 1)) (c n) R) (P : ∀ n, Matrix (c n) (c n) R)

theorem contract (hdd : ∀ n, d (n + 1) * d n = 0) (hdP : ∀ n, d n * P n = P (n + 1) * d n)
    (hPP : ∀ n, P n * P n = P n) (m0 : ℕ) (hb : ∀ n, m0 < n → IsEmpty (c n))
    (hac0 : ∀ x, d 0 *ᵥ x = 0 → P 0 *ᵥ x = x → x = 0)
    (hac : ∀ n x, d (n + 1) *ᵥ x = 0 → P (n + 1) *ᵥ x = x → ∃ y, d n *ᵥ y = x) :
    ∃ s : ∀ n, Matrix (c n) (c (n + 1)) R,
      P 0 = s 0 * d 0 ∧ ∀ n, P (n + 1) = d n * s n + s (n + 1) * d (n + 1) := by
  have hQ : ∀ k, ∃ s : ∀ n, Matrix (c n) (c (n + 1)) R, (∀ n, P n * s n = s n) ∧
      ∀ n, m0 - k ≤ n → P (n + 1) = d n * s n + s (n + 1) * d (n + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun n => 0, fun n => by simp, fun n hn => ?_⟩
      ext a
      exact (hb (n + 1) (by omega)).elim a
    | succ k ih =>
      obtain ⟨s, hsP, hs⟩ := ih
      by_cases hk : m0 ≤ k
      · exact ⟨s, hsP, fun n hn => hs n (by omega)⟩
      set N := m0 - (k + 1) with hN
      have hN1 : N + 1 = m0 - k := by omega
      set M := P (N + 1) - s (N + 1) * d (N + 1) with hM
      have hdM : d (N + 1) * M = 0 := by
        have e1 := hs (N + 1) (by omega)
        have e2 : d (N + 1) * s (N + 1) = P (N + 1 + 1) - s (N + 1 + 1) * d (N + 1 + 1) := by rw [e1]; abel
        rw [hM, Matrix.mul_sub, ← Matrix.mul_assoc, e2, Matrix.sub_mul, Matrix.mul_assoc (s _), hdd,
          Matrix.mul_zero, sub_zero, hdP, sub_self]
      have hPM : P (N + 1) * M = M := by
        rw [hM, Matrix.mul_sub, hPP, ← Matrix.mul_assoc, hsP]
      obtain ⟨T0, hT0⟩ := col_lift (d N) M (fun x => by
        have h1 : d (N + 1) *ᵥ (fun r => M r x) = 0 := by rw [mul_col, hdM]; rfl
        have h2 : P (N + 1) *ᵥ (fun r => M r x) = (fun r => M r x) := by rw [mul_col, hPM]
        exact hac N _ h1 h2)
      let T := P N * T0
      have hT : d N * T = M := by
        show d N * (P N * T0) = M
        rw [← Matrix.mul_assoc, hdP, Matrix.mul_assoc, hT0, hPM]
      have hTP : P N * T = T := by
        show P N * (P N * T0) = P N * T0
        rw [← Matrix.mul_assoc, hPP]
      refine ⟨Function.update s N T, fun n => ?_, fun n hn => ?_⟩
      · by_cases h : n = N
        · subst h; rw [Function.update_self]; exact hTP
        · rw [Function.update_of_ne h]; exact hsP n
      · by_cases h : n = N
        · subst h
          rw [Function.update_self, Function.update_of_ne (by omega), hT, hM]
          abel
        · rw [Function.update_of_ne h, Function.update_of_ne (by omega)]
          exact hs n (by omega)
  obtain ⟨s, hsP, hs⟩ := hQ m0
  refine ⟨s, ?_, fun n => hs n (by omega)⟩
  have hdM : d 0 * (P 0 - s 0 * d 0) = 0 := by
    have e1 := hs 0 (by omega)
    have e2 : d 0 * s 0 = P (0 + 1) - s (0 + 1) * d (0 + 1) := by rw [e1]; abel
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, e2, Matrix.sub_mul, Matrix.mul_assoc (s _), hdd,
      Matrix.mul_zero, sub_zero, hdP, sub_self]
  have hPM : P 0 * (P 0 - s 0 * d 0) = P 0 - s 0 * d 0 := by
    rw [Matrix.mul_sub, hPP, ← Matrix.mul_assoc, hsP]
  have : P 0 - s 0 * d 0 = 0 := col_zero _ (fun x => by
    have h1 : d 0 *ᵥ (fun r => (P 0 - s 0 * d 0) r x) = 0 := by rw [mul_col, hdM]; rfl
    have h2 : P 0 *ᵥ (fun r => (P 0 - s 0 * d 0) r x) = (fun r => (P 0 - s 0 * d 0) r x) := by rw [mul_col, hPM]
    exact hac0 _ h1 h2)
  exact sub_eq_zero.mp this

end contr
end ArtinGaloisProofs.IdempotentComplexCone
