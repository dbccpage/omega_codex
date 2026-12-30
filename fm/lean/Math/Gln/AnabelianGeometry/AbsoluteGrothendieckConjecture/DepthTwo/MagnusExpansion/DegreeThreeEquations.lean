import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthThreeStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo Matrix

noncomputable section

section Words

variable {h : ℕ}

def letterWordLeThree (j : Fin h) : nonemptyWordLe h 3 := ⟨[j], by simp⟩
def pairWordLeThree (j k : Fin h) : nonemptyWordLe h 3 := ⟨[j, k], by simp⟩
def wordThreeLengthThree (j k q : Fin h) : nonemptyWordLe h 3 := ⟨[j, k, q], by simp⟩

def wordLeThreeEnum : Fin h ⊕ (Fin h × Fin h) ⊕ (Fin h × Fin h × Fin h) → nonemptyWordLe h 3 :=
  Sum.elim letterWordLeThree (Sum.elim (fun t => pairWordLeThree t.1 t.2) (fun t => wordThreeLengthThree t.1 t.2.1 t.2.2))

theorem wordLeThreeEnum_bij : Function.Bijective (wordLeThreeEnum (h := h)) := by
  constructor
  · rintro (a | ⟨a, b⟩ | ⟨a, b, c⟩) (a' | ⟨a', b'⟩ | ⟨a', b', c'⟩) hab <;>
      simp_all [wordLeThreeEnum, letterWordLeThree, pairWordLeThree, wordThreeLengthThree, Subtype.ext_iff]
  · rintro ⟨l, h1, h2⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · simp at h1
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr (Sum.inl (a, b)), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (a, b, c)), rfl⟩
    · simp at h2; omega

theorem sum_nonemptyWordLe_three {M : Type} [AddCommMonoid M] (F : nonemptyWordLe h 3 → M) :
    ∑ w, F w = ∑ j, F (letterWordLeThree j) + ∑ j, ∑ k, F (pairWordLeThree j k) +
      ∑ j, ∑ k, ∑ q, F (wordThreeLengthThree j k q) := by
  rw [← Function.Bijective.sum_comp wordLeThreeEnum_bij F, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [wordLeThreeEnum, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, add_assoc]

end Words

section Leib

variable {h : ℕ} {K : Type} [CommRing K] (Θ3 : nonemptyWordLe h 3 → nonemptyWordLe h 3 → K) (hL : isWordLeibniz Θ3)
include hL

theorem derivation_wordOne_wordTwo_eq_zero (l k q : Fin h) : Θ3 (letterWordLeThree l) (pairWordLeThree k q) = 0 := by
  rw [hL (letterWordLeThree l) (letterWordLeThree k) (letterWordLeThree q) (pairWordLeThree k q) rfl, sum_nonemptyWordLe_three, sum_nonemptyWordLe_three]
  simp [letterWordLeThree, pairWordLeThree, wordThreeLengthThree]

theorem derivation_wordTwo_wordTwo (i l j k : Fin h) : Θ3 (pairWordLeThree i l) (pairWordLeThree j k) =
    (if l = k then Θ3 (letterWordLeThree i) (letterWordLeThree j) else 0) +
      (if i = j then Θ3 (letterWordLeThree l) (letterWordLeThree k) else 0) := by
  rw [hL (pairWordLeThree i l) (letterWordLeThree j) (letterWordLeThree k) (pairWordLeThree j k) rfl, sum_nonemptyWordLe_three, sum_nonemptyWordLe_three]
  simp [letterWordLeThree, pairWordLeThree, wordThreeLengthThree, ite_and, Finset.sum_ite_irrel]
  try (split_ifs <;> simp_all)

theorem derivation_wordTwo_wordThree_eq_zero (i l j k q : Fin h) : Θ3 (pairWordLeThree i l) (wordThreeLengthThree j k q) = 0 := by
  rw [hL (pairWordLeThree i l) (letterWordLeThree j) (pairWordLeThree k q) (wordThreeLengthThree j k q) rfl, sum_nonemptyWordLe_three,
    sum_nonemptyWordLe_three]
  have h0 : ∀ (l k q : Fin h) h1 h2, Θ3 ⟨[l], h1⟩ ⟨[k, q], h2⟩ = 0 := fun l k q _ _ => derivation_wordOne_wordTwo_eq_zero Θ3 hL l k q
  simp [letterWordLeThree, pairWordLeThree, wordThreeLengthThree, h0]

theorem derivation_wordThree_wordTwo (i l n j k : Fin h) : Θ3 (wordThreeLengthThree i l n) (pairWordLeThree j k) =
    (if n = k then Θ3 (pairWordLeThree i l) (letterWordLeThree j) else 0) +
      (if i = j then Θ3 (pairWordLeThree l n) (letterWordLeThree k) else 0) := by
  rw [hL (wordThreeLengthThree i l n) (letterWordLeThree j) (letterWordLeThree k) (pairWordLeThree j k) rfl, sum_nonemptyWordLe_three,
    sum_nonemptyWordLe_three]
  simp [letterWordLeThree, pairWordLeThree, wordThreeLengthThree, ite_and, Finset.sum_ite_irrel]
  try (split_ifs <;> simp_all)

theorem derivation_wordThree_wordThree (i l n j k q : Fin h) : Θ3 (wordThreeLengthThree i l n) (wordThreeLengthThree j k q) =
    (if l = k ∧ n = q then Θ3 (letterWordLeThree i) (letterWordLeThree j) else 0) +
      (if i = j then Θ3 (pairWordLeThree l n) (pairWordLeThree k q) else 0) := by
  rw [hL (wordThreeLengthThree i l n) (letterWordLeThree j) (pairWordLeThree k q) (wordThreeLengthThree j k q) rfl, sum_nonemptyWordLe_three,
    sum_nonemptyWordLe_three]
  simp [letterWordLeThree, pairWordLeThree, wordThreeLengthThree, ite_and, Finset.sum_ite_irrel]
  try (split_ifs <;> simp_all)

end Leib

section Eqs

variable {h : ℕ} {K : Type} [CommRing K]

theorem degree_three_equations_of_relator_fixed (Θ : nonemptyWordLe h 2 → nonemptyWordLe h 2 → K) (Θ3 : nonemptyWordLe h 3 → nonemptyWordLe h 3 → K)
    (m : nonemptyWordLe h 3 → K) (hB : ∀ w w', Θ3 (wordLengthTwoToThree w) (wordLengthTwoToThree w') = Θ w w')
    (hL : isWordLeibniz Θ3) (h1 : ∀ j, m (letterWordLeThree j) = 0)
    (hm : ∀ w, ∑ w', Θ3 w w' * m w' = m w) :
    fixedDegreeTwoThreeEquations (Matrix.of fun i j => Θ (wordOfLetter i) (wordOfLetter j)) (Matrix.of fun j k => m (pairWordLeThree j k))
      (fun i l j => Θ (wordOfPair i l) (wordOfLetter j)) (fun i l n => m (wordThreeLengthThree i l n)) := by
  have hP : ∀ i j, Θ3 (letterWordLeThree i) (letterWordLeThree j) = Θ (wordOfLetter i) (wordOfLetter j) :=
    fun i j => hB (wordOfLetter i) (wordOfLetter j)
  have hD : ∀ i l j, Θ3 (pairWordLeThree i l) (letterWordLeThree j) = Θ (wordOfPair i l) (wordOfLetter j) :=
    fun i l j => hB (wordOfPair i l) (wordOfLetter j)
  refine ⟨?_, fun i l n => ?_⟩
  · ext i l
    have e := hm (pairWordLeThree i l)
    rw [sum_nonemptyWordLe_three] at e
    simp only [h1, mul_zero, Finset.sum_const_zero, zero_add, derivation_wordTwo_wordTwo Θ3 hL,
      derivation_wordTwo_wordThree_eq_zero Θ3 hL, zero_mul, add_zero, add_mul, ite_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.mem_univ, if_true, hP] at e
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [← e]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · have e := hm (wordThreeLengthThree i l n)
    rw [sum_nonemptyWordLe_three] at e
    simp only [h1, mul_zero, Finset.sum_const_zero, zero_add, derivation_wordThree_wordTwo Θ3 hL,
      derivation_wordThree_wordThree Θ3 hL, derivation_wordTwo_wordTwo Θ3 hL, zero_mul, add_zero, add_mul, ite_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.mem_univ, if_true, hP, hD,
      ite_and] at e
    simp only [Matrix.of_apply]
    rw [← e]
    have hc : ∑ k, m (pairWordLeThree i k) * Θ (wordOfPair l n) (wordOfLetter k) =
        ∑ x, Θ (wordOfPair l n) (wordOfLetter x) * m (pairWordLeThree i x) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hc]
    ring

end Eqs

theorem G6a_of (p : ℕ) [Fact p.Prime] (hX : derivLengthThreeFixesRelator p) (hB : derivLengthThreeBlockEq p)
    (hL : derivLengthThreeLeibniz p) (hW : relatorMagnusDegreeTwoUnit p) : relatorDegreeTwoThreeEquations p := by
  intro h4 h1 H0 V _ _ _ _ _ _ g gen ρ e μ A Θ hg
  obtain ⟨hp, hyp, hμ, -, -⟩ := id hg
  obtain ⟨A3, hA3⟩ := h4 H0 V g gen ρ e hp hyp μ hμ 3
  obtain ⟨Θ3, hΘ3⟩ := h1 (nonemptyWordLe (g * 2) 3) H0 A3 hp hyp.1 hA3.2.2
  have hm := hX H0 V g gen ρ e μ A Θ hg A3 hA3 Θ3 hΘ3
  have hb := hB H0 V g gen ρ e μ A Θ hg A3 hA3 Θ3 hΘ3
  have hl := hL H0 V g gen ρ e μ A Θ hg A3 hA3 Θ3 hΘ3
  obtain ⟨hx1, hω⟩ := hW V g gen μ hμ
  refine ⟨Matrix.of fun j k => padicIntToComplexPadic p (μ (w21_x gen) [j, k]),
    fun i l n => padicIntToComplexPadic p (μ (w21_x gen) [i, l, n]), hω, ?_⟩
  exact degree_three_equations_of_relator_fixed Θ Θ3 (fun w => padicIntToComplexPadic p (μ (w21_x gen) w.1)) hb hl
    (fun j => by simp [letterWordLeThree, hx1])
    (fun w => by
      have := congrFun hm w
      simpa [infiniteMatrixMulVec, tsum_fintype] using this)

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
