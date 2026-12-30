import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TruncatedSeries.Ring

namespace AbsoluteGrothendieck.UniformWeights.TruncatedSeries
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R n : ℕ}

theorem wordHomogeneousPart_mul {a b : ℕ} {x y : truncatedWordSeries p R n} (hx : x ∈ wordLengthFiltration p R n a) (hy : y ∈ wordLengthFiltration p R n b) :
    wordHomogeneousPart (a + b) (x * y) = wordHomogeneousPart a x * wordHomogeneousPart b y := by
  refine truncatedWordSeries_ext fun w => ?_
  rw [c_hc, wordCoeff_mul₂ (wordHomogeneousPart a x)]
  split_ifs with hw
  · rw [wordCoeff_mul₂, Finset.sum_eq_single a, Finset.sum_eq_single a]
    · rw [c_hc, c_hc, if_pos (by simp only [List.length_take]; omega),
        if_pos (by simp only [List.length_drop]; omega)]
    · intro i _ hia
      rw [c_hc, if_neg (by simp only [List.length_take]; rename_i hi; simp at hi; omega), zero_mul]
    · intro h; simp at h; omega
    · intro i hi hia
      simp only [Finset.mem_range] at hi
      by_cases h1 : i < a
      · rw [hx _ (by simp only [List.length_take]; omega), zero_mul]
      · rw [hy _ (by simp only [List.length_drop]; omega), mul_zero]
    · intro h; simp at h; omega
  · symm
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [c_hc, c_hc]
    split_ifs with h1 h2
    · simp only [List.length_take, List.length_drop] at h1 h2; omega
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

def letterSeries₂ (a : Fin R) : truncatedWordSeries p R n := fun w => if w.1 = [a] then 1 else 0
theorem wordCoeff_letterSeries (a : Fin R) (w : W0 R n) : wordCoeff₂ (letterSeries₂ (p := p) a) w = if w.1 = [a] then 1 else 0 := rfl
theorem X_J (a : Fin R) : letterSeries₂ (p := p) (n := n) a ∈ wordLengthFiltration p R n 1 := by
  rw [mem_wordLengthFiltration_one, wordCoeff_letterSeries, if_neg (by simp)]

theorem wordCoeff_letterSeries_mul (a : Fin R) (y : truncatedWordSeries p R n) (w : W0 R n) :
    wordCoeff₂ (letterSeries₂ a * y) w = ∑ i ∈ Finset.range (w.1.length + 1),
      if i = 1 ∧ w.1.take 1 = [a] then wordCoeff₂ y ⟨w.1.drop 1, by have := w.2; simp; omega⟩ else 0 := by
  rw [wordCoeff_mul₂]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [wordCoeff_letterSeries]
  by_cases h : w.1.take i = [a]
  · have h1 : i = 1 := by
      have := congrArg List.length h; simp only [List.length_take, List.length_singleton] at this
      simp at hi; omega
    subst h1
    rw [if_pos h, if_pos ⟨rfl, h⟩, one_mul]
  · rw [if_neg h, zero_mul, if_neg]; rintro ⟨rfl, h2⟩; exact h h2

theorem wordCoeff_letterSeries_mul_cons (a : Fin R) (y : truncatedWordSeries p R n) (t : List (Fin R)) (h : (a :: t).length ≤ n) :
    wordCoeff₂ (letterSeries₂ a * y) ⟨a :: t, h⟩ = wordCoeff₂ y ⟨t, by simp at h; omega⟩ := by
  rw [wordCoeff_letterSeries_mul, Finset.sum_eq_single 1]
  · rw [if_pos ⟨rfl, by simp⟩]; rfl
  · intro i _ hi; rw [if_neg]; rintro ⟨h1, -⟩; exact hi h1
  · intro h1; simp at h1

theorem wordCoeff_letterSeries_mul_of_ne (a : Fin R) (y : truncatedWordSeries p R n) (w : W0 R n) (hw : w.1.take 1 ≠ [a]) :
    wordCoeff₂ (letterSeries₂ a * y) w = 0 := by
  rw [wordCoeff_letterSeries_mul]
  exact Finset.sum_eq_zero fun i _ => by rw [if_neg]; rintro ⟨-, h2⟩; exact hw h2

theorem wordCoeff_mul_letterSeries (a : Fin R) (y : truncatedWordSeries p R n) (w : W0 R n) :
    wordCoeff₂ (y * letterSeries₂ a) w = ∑ i ∈ Finset.range (w.1.length + 1),
      if w.1.drop i = [a] then wordCoeff₂ y ⟨w.1.take i, (List.length_take_le' i w.1).trans w.2⟩ else 0 := by
  rw [wordCoeff_mul₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wordCoeff_letterSeries]
  split_ifs <;> simp

theorem c_mulX_snoc (a : Fin R) (y : truncatedWordSeries p R n) (t : List (Fin R)) (h : (t ++ [a]).length ≤ n) :
    wordCoeff₂ (y * letterSeries₂ a) ⟨t ++ [a], h⟩ = wordCoeff₂ y ⟨t, by simp at h; omega⟩ := by
  rw [wordCoeff_mul_letterSeries, Finset.sum_eq_single t.length]
  · rw [if_pos (by simp)]; congr 1; apply Subtype.ext; simp
  · intro i hi hne
    rw [if_neg]
    intro h2
    have := congrArg List.length h2
    simp at this hi; omega
  · intro h1; simp at h1

def wordMonomial (v : W0 R n) : truncatedWordSeries p R n := fun w => if w = v then 1 else 0
theorem wordCoeff_wordMonomial (v w : W0 R n) : wordCoeff₂ (wordMonomial (p := p) v) w = if w = v then 1 else 0 := rfl

theorem wordMonomial_mem_wordLengthFiltration (v : W0 R n) : wordMonomial (p := p) v ∈ wordLengthFiltration p R n v.1.length := fun w hw => by
  rw [wordCoeff_wordMonomial, if_neg]; rintro rfl; omega

theorem eq_sum_wordCoeff_smul_wordMonomial (x : truncatedWordSeries p R n) : x = ∑ v, wordCoeff₂ x v • wordMonomial v := by
  refine truncatedWordSeries_ext fun w => ?_
  rw [wordCoeff_sum, Finset.sum_eq_single w]
  · rw [wordCoeff_smul₂, wordCoeff_wordMonomial, if_pos rfl, mul_one]
  · intro v _ hv; rw [wordCoeff_smul₂, wordCoeff_wordMonomial, if_neg (Ne.symm hv), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem wordMonomial_nil : wordMonomial (p := p) (emptyWord : W0 R n) = 1 :=
  truncatedWordSeries_ext fun w => by
    rw [wordCoeff_wordMonomial, wordCoeff_one]
    by_cases h : w.1 = []
    · rw [if_pos h, if_pos (Subtype.ext h)]
    · rw [if_neg h, if_neg (fun h2 => h (congrArg Subtype.val h2))]

theorem wordMonomial_cons (a : Fin R) (t : List (Fin R)) (h : (a :: t).length ≤ n) :
    wordMonomial (p := p) (⟨a :: t, h⟩ : W0 R n) = letterSeries₂ a * wordMonomial ⟨t, by simp at h; omega⟩ := by
  refine truncatedWordSeries_ext fun w => ?_
  obtain ⟨l, hl⟩ := w
  rcases l with _ | ⟨b, s⟩
  · rw [wordCoeff_wordMonomial, if_neg (by intro h2; cases congrArg Subtype.val h2), wordCoeff_letterSeries_mul_of_ne _ _ _ (by simp)]
  · by_cases hb : b = a
    · subst hb
      rw [wordCoeff_letterSeries_mul_cons, wordCoeff_wordMonomial, wordCoeff_wordMonomial]
      by_cases hs : s = t
      · subst hs; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (by intro h2; exact hs (by simpa using congrArg Subtype.val h2)),
          if_neg (by intro h2; exact hs (congrArg Subtype.val h2))]
    · rw [wordCoeff_wordMonomial, if_neg (by intro h2; exact hb (List.cons.inj (congrArg Subtype.val h2)).1),
        wordCoeff_letterSeries_mul_of_ne _ _ _ (by simpa using hb)]

def isAugmentedDerivation₂ (D : Module.End ℂ_[p] (truncatedWordSeries p R n)) : Prop :=
  (∀ x y, D (x * y) = D x * y + x * D y) ∧ ∀ y, wordCoeff₂ (D y) emptyWord = 0

variable {D : Module.End ℂ_[p] (truncatedWordSeries p R n)}

theorem isAugmentedDerivation_map_one (hD : isAugmentedDerivation₂ D) : D 1 = 0 := by
  have h := hD.1 1 1
  simp only [one_mul, mul_one] at h
  have h2 : D 1 + D 1 = D 1 + 0 := by rw [← h, add_zero]
  exact add_left_cancel h2

theorem derivation_wordMonomial_mem (hD : isAugmentedDerivation₂ D) : ∀ (l : List (Fin R)) (h : l.length ≤ n),
    D (wordMonomial ⟨l, h⟩) ∈ wordLengthFiltration p R n l.length := by
  intro l
  induction l with
  | nil => intro h; rw [show (⟨[], h⟩ : W0 R n) = emptyWord from rfl, wordMonomial_nil, isAugmentedDerivation_map_one hD]; exact Submodule.zero_mem _
  | cons a t ih =>
    intro h
    rw [wordMonomial_cons, hD.1]
    have h1 := mul_mem_wordLengthFiltration ((mem_wordLengthFiltration_one).mpr (hD.2 (letterSeries₂ a))) (wordMonomial_mem_wordLengthFiltration (p := p) (⟨t, by simp at h; omega⟩ : W0 R n))
    have h2 := mul_mem_wordLengthFiltration (X_J (p := p) (n := n) a) (ih (by simp at h; omega))
    simp only [List.length_cons]
    exact Submodule.add_mem _ (wordLengthFiltration_antitone (by simp) h1) (wordLengthFiltration_antitone (by omega) h2)

theorem derivation_mem_wordLengthFiltration (hD : isAugmentedDerivation₂ D) {k : ℕ} {x : truncatedWordSeries p R n} (hx : x ∈ wordLengthFiltration p R n k) : D x ∈ wordLengthFiltration p R n k := by
  rw [eq_sum_wordCoeff_smul_wordMonomial x, map_sum]
  refine Submodule.sum_mem _ fun v _ => ?_
  rw [map_smul]
  by_cases hv : v.1.length < k
  · rw [hx v hv, zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (wordLengthFiltration_antitone (by omega) (derivation_wordMonomial_mem hD v.1 v.2))

theorem hc_D (hD : isAugmentedDerivation₂ D) {k : ℕ} {x : truncatedWordSeries p R n} (hx : x ∈ wordLengthFiltration p R n k) :
    wordHomogeneousPart k (D x) = wordHomogeneousPart k (D (wordHomogeneousPart k x)) := by
  have h := derivation_mem_wordLengthFiltration hD (sub_hc hx)
  rw [map_sub] at h
  have h2 := wordHomogeneousPart_eq_zero_of_mem_succ h
  rw [wordHomogeneousPart_sub, sub_eq_zero] at h2
  exact h2

end
end AbsoluteGrothendieck.UniformWeights.TruncatedSeries
