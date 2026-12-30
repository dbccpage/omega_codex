import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.UnconditionalSteps

open Complex
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.ArchimedeanWhittaker

theorem rA_complex_eq (x : CharacterEntry) : rA ℂ x = x.2 + x.1 / 2 := by
  have : dd ℂ = 2 := by simp [dd]
  rw [rA, this]; push_cast; ring

theorem s_count : St_count := by
  intro P Q x hP hQ e h0 h1
  let p : ℂ → Prop := fun w => ∃ n : ℕ, w = rA ℂ x + n
  let p' : ℂ → Prop := fun w => ∃ n : ℕ, w = rA ℂ (x.1, -conj x.2) + 1 + n
  have one : ∀ y : CharacterEntry, |y.2.re| ≤ 1 / 2 → (if p (rA ℂ y) then 1 else 0 : ℕ) = (if x = y then 1 else 0) + if p' (rA ℂ (y.1, -conj y.2)) then 1 else 0 := by
    rintro ⟨i, z⟩ hy
    obtain ⟨j, w⟩ := x
    obtain ⟨a, b⟩ := abs_le.1 hy
    simp only [p, p', rA_complex_eq, Complex.ext_iff, Prod.ext_iff] at *
    simp only [add_re, add_im, div_ofNat_re, div_ofNat_im, intCast_re, intCast_im, natCast_re, natCast_im, neg_re, neg_im, conj_re, conj_im, one_re, one_im,
      zero_div, add_zero, neg_neg]
    split_ifs with c d f f d f f <;> try rfl
    all_goals exfalso
    · obtain ⟨n, f, -⟩ := f
      obtain ⟨rfl, d, -⟩ := d
      have := n.cast_nonneg (α := ℝ); linarith
    · obtain ⟨n, c, c'⟩ := c
      have u : i - j - 2 * n < 2 := by exact_mod_cast (show ((i : ℝ) - j - 2 * n < 2) by linarith)
      have l : -1 < i - j - 2 * n := by exact_mod_cast (show (-1 : ℝ) < i - j - 2 * n by linarith)
      by_cases g : i = j
      · subst g
        obtain rfl : n = 0 := by omega
        exact d ⟨rfl, by simp at c; linarith, c'.symm⟩
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, i - j = n + 1 + m := ⟨(i - j - n - 1).toNat, by omega⟩
        have : (i : ℝ) - j = n + 1 + m := by exact_mod_cast hm
        exact f ⟨m, by linarith, c'⟩
    · exact c ⟨0, by simp [d.1, d.2.1], d.2.2.symm⟩
    · exact c ⟨0, by simp [d.1, d.2.1], d.2.2.symm⟩
    · obtain ⟨n, f, f'⟩ := f
      have l : -2 < i - j - 2 * n - 2 := by exact_mod_cast (show (-2 : ℝ) < i - j - 2 * n - 2 by linarith)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, i - j = n + 1 + m := ⟨(i - j - n - 1).toNat, by omega⟩
      have : (i : ℝ) - j = n + 1 + m := by exact_mod_cast hm
      exact c ⟨m, by linarith, f'⟩
  have all : ∀ R : Multiset CharacterEntry, (∀ y ∈ R, |y.2.re| ≤ 1 / 2) →
      (R.map (rA ℂ)).countP p = R.count x + ((R.map fun y => (y.1, -conj y.2)).map (rA ℂ)).countP p' := fun R => by
    induction R using Multiset.induction_on with
    | empty => simp
    | cons y R ih =>
      intro h
      simp only [Multiset.map_cons, Multiset.countP_cons, Multiset.count_cons]
      rw [ih fun z hz => h z (Multiset.mem_cons_of_mem hz), one y (h y (Multiset.mem_cons_self ..))]
      exact add_add_add_comm ..
  have a := all P hP.2
  have b := all Q hQ.2
  rw [hP.1, e] at a
  rw [hQ.1] at b
  omega

end GeneralLinearForms.NoTransfers
