import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.PolynomialAutomorphism

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPolynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem polynomialSpanOverAdditiveSubring_holds : PolynomialSpanOverAdditiveSubring p := by
  intro k _ g j κ υ φ hκ hφ
  set ρ := MvPolynomial.bind₁ (Function.update (MvPolynomial.X : Fin g → MvPolynomial (Fin g) k) j
    (MvPolynomial.C κ⁻¹ * (MvPolynomial.X j ^ p + MvPolynomial.C υ * MvPolynomial.X j - φ)))
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let G : MvPolynomial (Fin g) k → Prop := fun P => ∃ h : ℕ → MvPolynomial (Fin g) k,
    P = ∑ l ∈ Finset.range p, MvPolynomial.X j ^ l * ρ (h l)
  have G0 : G 0 := ⟨fun _ => 0, by simp⟩
  have Gadd : ∀ a b, G a → G b → G (a + b) := by
    rintro a b ⟨ha, rfl⟩ ⟨hb, rfl⟩
    exact ⟨fun l => ha l + hb l, by simp [mul_add, Finset.sum_add_distrib]⟩
  have Gmon : ∀ l r, l < p → G (MvPolynomial.X j ^ l * ρ r) := by
    intro l r hl
    refine ⟨fun m => if m = l then r else 0, ?_⟩
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.2 hl) h
  have Grho : ∀ r Q, G Q → G (ρ r * Q) := by
    rintro r Q ⟨h, rfl⟩
    exact ⟨fun l => r * h l, by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; rw [map_mul]; ring⟩
  have hρφ : ρ φ = φ := c_bind_fix j _ φ hφ
  have hXp : MvPolynomial.X j ^ p = ρ (MvPolynomial.C κ * MvPolynomial.X j + φ) -
      MvPolynomial.C υ * MvPolynomial.X j := by
    rw [map_add, hρφ, map_mul, MvPolynomial.algHom_C]
    simp only [ρ, MvPolynomial.bind₁_X_right, Function.update_self, MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hκ, MvPolynomial.C_1, one_mul]
    ring
  have GXj : ∀ Q, G Q → G (MvPolynomial.X j * Q) := by
    rintro Q ⟨h, rfl⟩
    rw [Finset.mul_sum]
    refine Finset.sum_induction _ G Gadd G0 fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [← mul_assoc, ← pow_succ']
    rcases Nat.lt_or_ge (l + 1) p with h1 | h1
    · exact Gmon _ _ h1
    · have hl' : l + 1 = p := le_antisymm (by omega) h1
      rw [hl', hXp, sub_mul]
      have e1 : ρ (MvPolynomial.C κ * MvPolynomial.X j + φ) * ρ (h l) =
          MvPolynomial.X j ^ 0 * ρ ((MvPolynomial.C κ * MvPolynomial.X j + φ) * h l) := by
        rw [pow_zero, one_mul, map_mul]
      have e2 : -(MvPolynomial.C υ * MvPolynomial.X j * ρ (h l)) =
          MvPolynomial.X j ^ 1 * ρ (MvPolynomial.C (-υ) * h l) := by
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, map_neg]; ring
      rw [sub_eq_add_neg, e1, e2]
      exact Gadd _ _ (Gmon _ _ (by omega)) (Gmon _ _ hp1)
  have HasAllGauges : ∀ P Q, G Q → G (P * Q) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      intro Q hQ
      have : MvPolynomial.C a = ρ (MvPolynomial.C a) := by simp
      rw [this]; exact Grho _ _ hQ
    | add a b ha hb => intro Q hQ; rw [add_mul]; exact Gadd _ _ (ha Q hQ) (hb Q hQ)
    | mul_X a i ha =>
      intro Q hQ
      rw [mul_assoc]
      refine ha _ ?_
      by_cases hi : i = j
      · subst hi; exact GXj Q hQ
      · have : MvPolynomial.X i = ρ (MvPolynomial.X i) := by
          simp [ρ, Function.update_of_ne hi]
        rw [this]; exact Grho _ _ hQ
  intro P
  obtain ⟨h, hh⟩ := HasAllGauges P 1 (by
    have := Gmon 0 1 (by omega); simpa using this)
  refine ⟨fun l => h l, ?_⟩
  rw [mul_one] at hh
  rw [hh, Fin.sum_univ_eq_sum_range (fun l => MvPolynomial.X j ^ l * ρ (h l)) p]

end

end AbsoluteGrothendieck.UltrametricPolydiscs
