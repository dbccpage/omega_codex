import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteNormalForms

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeRowReduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalHecke

variable {n : ℕ} {A : Type} [CommRing A]

lemma sum_add_single_mul (w : Fin n → A) (X : Matrix (Fin n) (Fin n) A) (b b' : Fin n) (s : A) :
    ∑ j, (w + Pi.single b s : Fin n → A) j * X j b' = ∑ j, w j * X j b' + s * X b b' := by
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma row_aux (c : Fin n → ℕ) (X : Matrix (Fin n) (Fin n) A) (hX : IsUpperTriangularWithDiag X (fun a => (c a : A)))
    (hr : ∀ b (r : A), ∃ t : ℕ, t < c b ∧ (c b : A) ∣ r - t) (a : Fin n) (m : ℕ) :
    ∃ w : Fin n → A, (∀ j, j < a → w j = 0) ∧ w a = 1 ∧
      ∀ b, a < b → b.val < m → ∃ t : ℕ, t < c b ∧ ∑ j, w j * X j b = t := by
  induction m with
  | zero => exact ⟨Pi.single a 1, fun j hj => by simp [hj.ne], by simp, fun b _ h => absurd h (by omega)⟩
  | succ m ih =>
    obtain ⟨w, h1, h2, h3⟩ := ih
    by_cases h : ∃ hm : m < n, a < ⟨m, hm⟩
    · obtain ⟨hm, ham⟩ := h
      set b : Fin n := ⟨m, hm⟩ with hb
      obtain ⟨t, ht, s, hs⟩ := hr b (∑ j, w j * X j b)
      refine ⟨w + Pi.single b (-s), fun j hj => ?_, ?_, fun b' hab hb' => ?_⟩
      · have : j ≠ b := (hj.trans ham).ne
        simp [h1 j hj, this]
      · simp [h2, ham.ne]
      · rw [sum_add_single_mul]
        by_cases hbb : b' = b
        · subst hbb
          refine ⟨t, ht, ?_⟩
          rw [hX.2 b]
          linear_combination hs
        · have hlt : b' < b := by
            have h4 : b'.val ≠ m := fun h => hbb (Fin.ext h)
            show b'.val < m
            omega
          obtain ⟨t', ht', e⟩ := h3 b' hab hlt
          exact ⟨t', ht', by rw [hX.1 b b' hlt, mul_zero, add_zero, e]⟩
    · refine ⟨w, h1, h2, fun b hab hb => h3 b hab ?_⟩
      by_contra hlt
      have : b.val = m := by omega
      exact h ⟨this ▸ b.2, by convert hab using 1; exact Fin.ext this.symm⟩

lemma row (c : Fin n → ℕ) (X : Matrix (Fin n) (Fin n) A) (hX : IsUpperTriangularWithDiag X (fun a => (c a : A)))
    (hr : ∀ b (r : A), ∃ t : ℕ, t < c b ∧ (c b : A) ∣ r - t) (a : Fin n) :
    ∃ (w : Fin n → A) (T : Fin n → ℕ), (∀ j, j < a → w j = 0) ∧ w a = 1 ∧ (∀ b, b < a → T b = 0) ∧
      T a = c a ∧ (∀ b, a < b → T b < c b) ∧ ∀ b, ∑ j, w j * X j b = T b := by
  obtain ⟨w, h1, h2, h3⟩ := row_aux c X hX hr a n
  choose t ht1 ht2 using fun b (h : a < b) => h3 b h b.2
  refine ⟨w, fun b => if h : a < b then t b h else if b = a then c a else 0, h1, h2, ?_, ?_, ?_, ?_⟩
  · intro b hb
    simp [hb.ne, not_lt.2 hb.le]
  · simp
  · intro b hb
    simp [hb, ht1]
  · intro b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, ht2]
    · subst h
      rw [Finset.sum_eq_single a]
      · simp [h2, hX.2 a]
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with h | h
        · rw [h1 j h, zero_mul]
        · rw [hX.1 j a h, mul_zero]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [h.ne, not_lt.2 h.le]
      · intro j _
        rcases lt_or_ge j a with h' | h'
        · rw [h1 j h', zero_mul]
        · rw [hX.1 j b (h.trans_le h'), mul_zero]

theorem main : St_red := by
  intro n A _ c X hc hX hr
  choose w T h1 h2 h3 h4 h5 h6 using row c X hX hr
  have hle : ∀ b, c b ≤ ∏ a, c a := fun b =>
    Nat.le_of_dvd (Finset.prod_pos fun a _ => hc a) (Finset.dvd_prod_of_mem c (Finset.mem_univ b))
  refine ⟨of w, T, ⟨fun a b h => h1 a b h, h2⟩, ?_, h4, ?_⟩
  · simp only [HermiteNormalForms, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun a b => ?_, by simp [h4], fun a b => ⟨h3 a b, fun h => by rw [h4]; exact h5 a b h⟩⟩
    rcases lt_trichotomy a b with h | h | h
    · have := h5 a b h; have := hle b; omega
    · subst h; rw [h4]; have := hle a; omega
    · rw [h3 a b h]; omega
  · ext a b
    simp only [Matrix.mul_apply, of_apply, cst]
    exact h6 a b

end GeneralLinearForms.Proofs₂.HeckeRowReduction
