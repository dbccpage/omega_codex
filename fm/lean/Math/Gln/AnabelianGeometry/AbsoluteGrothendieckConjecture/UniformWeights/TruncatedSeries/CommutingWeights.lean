import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TruncatedSeries.Derivation

namespace AbsoluteGrothendieck.UniformWeights.TruncatedSeries
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R n : ℕ}

theorem hc_add (k : ℕ) (x y : truncatedWordSeries p R n) : wordHomogeneousPart k (x + y) = wordHomogeneousPart k x + wordHomogeneousPart k y :=
  truncatedWordSeries_ext fun w => by simp only [c_hc, wordCoeff_add₂]; split_ifs <;> simp
theorem isWordHomogeneous_sub {k : ℕ} {x y : truncatedWordSeries p R n} (hx : isWordHomogeneous k x) (hy : isWordHomogeneous k y) : isWordHomogeneous k (x - y) :=
  fun w hw => by rw [wordCoeff_sub₂, hx w hw, hy w hw, sub_zero]
theorem isWordHomogeneous_smul {k : ℕ} (a : ℂ_[p]) {x : truncatedWordSeries p R n} (hx : isWordHomogeneous k x) : isWordHomogeneous k (a • x) :=
  fun w hw => by rw [wordCoeff_smul₂, hx w hw, mul_zero]

theorem exists_wordCoeff_ne_zero {x : truncatedWordSeries p R n} (h : x ≠ 0) : ∃ w, wordCoeff₂ x w ≠ 0 := by
  by_contra h2; push Not at h2; exact h (truncatedWordSeries_ext fun w => by rw [h2 w, wordCoeff_zero₂])

theorem c_mulH {A : ℕ} {a : truncatedWordSeries p R n} (ha : isWordHomogeneous A a) (b : truncatedWordSeries p R n) (w : W0 R n)
    (u v : List (Fin R)) (hu : u.length ≤ n) (hv : v.length ≤ n) (hw : w.1 = u ++ v) (hA : u.length = A) :
    wordCoeff₂ (a * b) w = wordCoeff₂ a ⟨u, hu⟩ * wordCoeff₂ b ⟨v, hv⟩ := by
  rw [wordCoeff_mul₂, Finset.sum_eq_single A]
  · congr 2
    · apply Subtype.ext; simp only; rw [hw, ← hA]; simp
    · apply Subtype.ext; simp only; rw [hw, ← hA]; simp
  · intro i hi hiA
    simp only [Finset.mem_range] at hi
    rw [ha _ (by simp only [List.length_take]; omega), zero_mul]
  · intro h; exfalso; apply h
    have := congrArg List.length hw
    simp only [List.length_append] at this
    simp only [Finset.mem_range]; omega

theorem isWordHomogeneous_mul {A B : ℕ} {a b : truncatedWordSeries p R n} (ha : isWordHomogeneous A a) (hb : isWordHomogeneous B b) : isWordHomogeneous (A + B) (a * b) := by
  intro w hw
  rw [wordCoeff_mul₂]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Finset.mem_range] at hi
  by_cases h1 : i = A
  · rw [hb _ (by simp only [List.length_drop]; omega), mul_zero]
  · rw [ha _ (by simp only [List.length_take]; omega), zero_mul]

theorem eq_zero_of_isWordHomogeneous_mul_eq_zero {B C : ℕ} {b z : truncatedWordSeries p R n} (hb : isWordHomogeneous B b) (hb0 : b ≠ 0) (hz : isWordHomogeneous C z)
    (hBC : B + C ≤ n) (h : b * z = 0) : z = 0 := by
  obtain ⟨w0, hw0⟩ := exists_wordCoeff_ne_zero hb0
  have hl : w0.1.length = B := by by_contra h2; exact hw0 (hb w0 h2)
  refine truncatedWordSeries_ext fun y => ?_
  by_cases hy : y.1.length = C
  · have h2 := congrArg (fun x => wordCoeff₂ x ⟨w0.1 ++ y.1, by simp; omega⟩) h
    rw [c_mulH hb z _ w0.1 y.1 w0.2 y.2 rfl hl, wordCoeff_zero₂] at h2
    exact (mul_eq_zero.mp h2).resolve_left hw0
  · exact hz y hy

theorem exists_eq_mul_of_isWordHomogeneous_commute {A B : ℕ} {a b : truncatedWordSeries p R n} (ha : isWordHomogeneous A a) (hb : isWordHomogeneous B b) (hb0 : b ≠ 0) (hBA : B ≤ A)
    (hAB : A + B ≤ n) (hc : a * b = b * a) : ∃ c : truncatedWordSeries p R n, isWordHomogeneous (A - B) c ∧ a = b * c := by
  obtain ⟨w0, hw0⟩ := exists_wordCoeff_ne_zero hb0
  have hl : w0.1.length = B := by by_contra h2; exact hw0 (hb w0 h2)
  let c : truncatedWordSeries p R n := fun z => if h : z.1.length = A - B then
    wordCoeff₂ a ⟨z.1 ++ w0.1, by simp; omega⟩ / wordCoeff₂ b w0 else 0
  have hcc : ∀ z : W0 R n, wordCoeff₂ c z = if h : z.1.length = A - B then
      wordCoeff₂ a ⟨z.1 ++ w0.1, by simp; omega⟩ / wordCoeff₂ b w0 else 0 := fun z => rfl
  refine ⟨c, fun z hz => by rw [hcc, dif_neg hz], truncatedWordSeries_ext fun y => ?_⟩
  by_cases hy : y.1.length = A
  · have h2 := congrArg (fun x => wordCoeff₂ x ⟨y.1 ++ w0.1, by simp; omega⟩) hc
    have e1 : y.1 ++ w0.1 = y.1.take B ++ (y.1.drop B ++ w0.1) := by rw [← List.append_assoc, List.take_append_drop]
    rw [c_mulH ha b _ y.1 w0.1 y.2 w0.2 rfl hy,
      c_mulH hb a _ (y.1.take B) (y.1.drop B ++ w0.1) (by simp; omega) (by simp; omega) e1 (by simp; omega)] at h2
    rw [c_mulH hb c y (y.1.take B) (y.1.drop B) (by simp; omega) (by simp; omega) (by simp) (by simp; omega),
      hcc, dif_pos (by simp; omega)]
    field_simp
    exact h2
  · rw [ha y hy]
    have := isWordHomogeneous_mul hb (show isWordHomogeneous (A - B) c from fun z hz => by rw [hcc, dif_neg hz]) y (by omega)
    exact this.symm

variable {D : Module.End ℂ_[p] (truncatedWordSeries p R n)}

theorem hc0_D (hD : isAugmentedDerivation₂ D) (x : truncatedWordSeries p R n) : wordHomogeneousPart 0 (D x) = 0 :=
  truncatedWordSeries_ext fun w => by
    rw [c_hc]
    split_ifs with h
    · rw [show w = emptyWord from Subtype.ext (List.eq_nil_of_length_eq_zero h), hD.2]; rfl
    · rfl

theorem wordHomogeneousPart_weight_sub_of_mul (hD : isAugmentedDerivation₂ D) {B C : ℕ} {b c : truncatedWordSeries p R n} (hb : isWordHomogeneous B b) (hb0 : b ≠ 0) (hc : isWordHomogeneous C c)
    (hBC : B + C ≤ n) {α β : ℂ_[p]} (ha : wordHomogeneousPart (B + C) (D (b * c)) = α • (b * c))
    (hbw : wordHomogeneousPart B (D b) = β • b) : wordHomogeneousPart C (D c) = (α - β) • c := by
  rw [hD.1, hc_add, wordHomogeneousPart_mul (derivation_mem_wordLengthFiltration hD (H_J hb)) (H_J hc),
    wordHomogeneousPart_mul (H_J hb) (derivation_mem_wordLengthFiltration hD (H_J hc)), hbw, hc_H hb, hc_H hc] at ha
  have h0 : b * (wordHomogeneousPart C (D c) - (α - β) • c) = 0 := by
    rw [mul_sub, mul_smul_comm, sub_smul, ← ha, smul_mul_assoc]; abel
  exact sub_eq_zero.mp (eq_zero_of_isWordHomogeneous_mul_eq_zero hb hb0 (isWordHomogeneous_sub (H_hc C _) (isWordHomogeneous_smul _ hc)) hBC h0)

theorem degree_mul_weight_eq_of_commute (hD : isAugmentedDerivation₂ D) : ∀ (N A B : ℕ), A + B = N → 1 ≤ A → 1 ≤ B → A + B ≤ n →
    ∀ (a b : truncatedWordSeries p R n) (α β : ℂ_[p]), isWordHomogeneous A a → isWordHomogeneous B b → a ≠ 0 → b ≠ 0 →
    wordHomogeneousPart A (D a) = α • a → wordHomogeneousPart B (D b) = β • b → a * b = b * a → (A : ℂ_[p]) * β = B * α := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have key : ∀ (A B : ℕ), A + B = N → 1 ≤ A → 1 ≤ B → A + B ≤ n →
      ∀ (a b : truncatedWordSeries p R n) (α β : ℂ_[p]), isWordHomogeneous A a → isWordHomogeneous B b → a ≠ 0 → b ≠ 0 →
      wordHomogeneousPart A (D a) = α • a → wordHomogeneousPart B (D b) = β • b → a * b = b * a → B ≤ A →
      (A : ℂ_[p]) * β = B * α := by
    intro A B hN hA hB hn a b α β ha hb ha0 hb0 haw hbw hab hBA
    obtain ⟨c, hc, rfl⟩ := exists_eq_mul_of_isWordHomogeneous_commute ha hb hb0 hBA hn hab
    have hc0 : c ≠ 0 := by rintro rfl; exact ha0 (mul_zero b)
    have hAeq : B + (A - B) = A := by omega
    have hcw := wordHomogeneousPart_weight_sub_of_mul hD hb hb0 hc (by omega) (by rw [hAeq]; exact haw) hbw
    rcases Nat.eq_or_lt_of_le hBA with hE | hL
    · subst hE
      rw [Nat.sub_self, hc0_D hD] at hcw
      have := (smul_eq_zero.mp hcw.symm).resolve_right hc0
      rw [sub_eq_zero.mp this]
    · have hcb : c * b = b * c := by
        have h1 : b * (c * b - b * c) = 0 := by
          calc b * (c * b - b * c) = b * c * b - b * (b * c) := by noncomm_ring
            _ = 0 := by rw [hab, sub_self]
        have hcbH : isWordHomogeneous A (c * b) := by have := isWordHomogeneous_mul hc hb; rwa [Nat.sub_add_cancel hBA] at this
        have hbcH : isWordHomogeneous A (b * c) := by have := isWordHomogeneous_mul hb hc; rwa [hAeq] at this
        exact sub_eq_zero.mp (eq_zero_of_isWordHomogeneous_mul_eq_zero hb hb0 (isWordHomogeneous_sub hcbH hbcH) (by omega) h1)
      have := ih (A - B + B) (by omega) (A - B) B rfl (by omega) hB (by omega) c b (α - β) β hc hb hc0 hb0
        hcw hbw hcb
      rw [Nat.cast_sub hBA] at this
      linear_combination this
  intro A B hN hA hB hn a b α β ha hb ha0 hb0 haw hbw hab
  by_cases hBA : B ≤ A
  · exact key A B hN hA hB hn a b α β ha hb ha0 hb0 haw hbw hab hBA
  · have := key B A (by omega) hB hA (by omega) b a β α hb ha hb0 ha0 hbw haw hab.symm (by omega)
    linear_combination -this

end
end AbsoluteGrothendieck.UniformWeights.TruncatedSeries
