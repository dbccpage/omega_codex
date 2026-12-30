import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F]
omit [Fact p.Prime] [Algebra (Qb p) F] in
theorem nonarchimedean_sum_le_of_forall_le {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → F) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hw _ _).trans (max_le (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem nonarchimedean_aeval_le_of_coeff_le (K : IntermediateField (Qb p) F) {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w) (g : K[X]) (a : F)
    (B : ℝ) (hB : 0 ≤ B) (hg : ∀ i, w (g.coeff i) ≤ B) (ha : w a ≤ 1) : w (aeval a g) ≤ B := by
  rw [aeval_eq_sum_range]
  refine nonarchimedean_sum_le_of_forall_le hw _ _ B hB fun i _ => ?_
  rw [Algebra.smul_def, w.map_mul, map_pow]
  calc w (algebraMap K F (g.coeff i)) * w a ^ i ≤ B * 1 :=
        mul_le_mul (hg i) (pow_le_one₀ (w.nonneg a) ha) (pow_nonneg (w.nonneg a) i) hB
    _ = B := mul_one B
theorem exists_natDegree_minpoly_le_of_fg (K L : IntermediateField (Qb p) F) [Algebra.IsAlgebraic K F] (hL : L.FG) :
    ∃ d : ℕ, ∀ a ∈ L, (minpoly K a).natDegree ≤ d := by
  obtain ⟨s, hs⟩ := hL
  have : FiniteDimensional K (adjoin K (s : Set F)) :=
    finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  refine ⟨Module.finrank K (adjoin K (s : Set F)), fun a ha => ?_⟩
  have hle : L ≤ (adjoin K (s : Set F)).restrictScalars (Qb p) := by
    rw [← hs, adjoin_le_iff]
    exact fun x hx => subset_adjoin K _ hx
  have hmem : a ∈ adjoin K (s : Set F) := hle ha
  have h1 := minpoly.natDegree_le (A := K) (⟨a, hmem⟩ : adjoin K (s : Set F))
  rwa [IntermediateField.minpoly_eq] at h1
theorem exists_uniform_pos_le_one_of_finset {ι : Type} (s : Finset ι) (P : ι → ℝ → Prop) (hm : ∀ i δ δ', δ' ≤ δ → P i δ → P i δ')
    (h : ∀ i ∈ s, ∃ δ > 0, P i δ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i ∈ s, P i δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s hi ih =>
    obtain ⟨δ, h0, h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨δ', h0', h2'⟩ := h i (Finset.mem_insert_self i s)
    refine ⟨min δ δ', lt_min h0 h0', (min_le_left _ _).trans h1, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hm _ _ _ (min_le_right _ _) h2'
    · exact hm _ _ _ (min_le_left _ _) (h2 j hj)
theorem t1h_h2 (h1 : H1) : H2 := by
  intro p _ F _ _ u L hu halg huL hLfg K hKL w S huK hw hUe hS hTcK w1 w2 hw1 hw2 ε hε
  have hM := (h1 p F u L hu halg huL hLfg).1
  have hAK : (Qb p)⟮u⟯ ≤ K := adjoin_simple_le_iff.2 huK
  have : Algebra.IsAlgebraic K F := isAlgebraic_of_intermediateField_le hAK
  obtain ⟨d, hd⟩ := exists_natDegree_minpoly_le_of_fg K L hLfg
  have nv : ∀ {w : AbsoluteValue F ℝ}, DiscValueCondition p w u → NormalizedValueCondition p w := fun h => by
    obtain ⟨_, r, hr⟩ := h
    exact hr.1
  obtain ⟨ε', hε0, hε1, hεε⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ 1 ∧ ε' ≤ ε :=
    ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨δ1, hδ1, hL1⟩ := hTcK w1 w hw1 hw (ε' ^ d) (pow_pos hε0 d)
  obtain ⟨ρ, hρ0, hρ1, hρδ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ δ1 :=
    ⟨min δ1 1, lt_min hδ1 one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨ρ2, hρ2, hρ21, hlink⟩ := exists_uniform_pos_le_one_of_finset (S ×ˢ S)
    (fun b δ => ∀ a ∈ Bd u L, b.2 a ≤ δ → b.1 a ≤ ρ) (fun b δ δ' hδ h a ha h' => h a ha (h'.trans hδ))
    (fun b hb => (hS b.1 (Finset.mem_product.1 hb).1).2 b.2 (Finset.mem_product.1 hb).2 ρ hρ0)
  obtain ⟨δ4, hδ4, hL4⟩ := hTcK w w2 hw hw2 (ρ2 ^ d / 2) (by positivity)
  refine ⟨δ4, hδ4, fun a ha ha2 => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = minpoly K a := ⟨_, rfl⟩
  have hint : IsIntegral K a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have hn : f.natDegree ≤ d := hf ▸ hd a ha.1
  have hn0 : f.natDegree ≠ 0 := hf ▸ (minpoly.natDegree_pos hint).ne'
  have hcK : ∀ i, (f.coeff i : F) ∈ Bd u K := fun i => hf ▸ minpoly_coeff_mem_boundedOverDisc K L hu huK ha i
  have hcL : ∀ i, (f.coeff i : F) ∈ Bd u L := fun i => ⟨hKL (hcK i).1, (hcK i).2⟩
  have hf0 : aeval a f = 0 := hf ▸ minpoly.aeval K a
  have hfm : f.Monic := hf ▸ minpoly.monic hint
  have hF2 : w2 (f.coeff 0) ≤ w2 a := by
    have h2 : aeval a f.divX * a + (f.coeff 0 : F) = 0 := by
      have h3 := hf0
      rw [← divX_mul_X_add f, map_add, map_mul, aeval_X, aeval_C] at h3
      exact h3
    have h4 : (f.coeff 0 : F) = -(aeval a f.divX * a) := by linear_combination h2
    rw [h4, w2.map_neg, w2.map_mul]
    have h5 := nonarchimedean_aeval_le_of_coeff_le K (nv hw2).1 f.divX a 1 zero_le_one (fun i => by
      rw [coeff_divX]
      exact hM w2 (nv hw2) hw2.1.le _ (hcL (i + 1))) (hM w2 (nv hw2) hw2.1.le a ha)
    calc w2 (aeval a f.divX) * w2 a ≤ 1 * w2 a := mul_le_mul_of_nonneg_right h5 (w2.nonneg a)
      _ = w2 a := one_mul _
  have h3 : w (f.coeff 0) ≤ ρ2 ^ d / 2 := hL4 _ (hcK 0) (hF2.trans ha2)
  have h4 : w (f.coeff 0) < ρ2 ^ f.natDegree := by
    have e1 : ρ2 ^ d ≤ ρ2 ^ f.natDegree := pow_le_pow_of_le_one hρ2.le hρ21 hn
    have e2 := pow_pos hρ2 d
    linarith
  obtain ⟨w', hw'1, hw'2, hw'3⟩ : ∃ w', NormalizedValueCondition p w' ∧ (∀ b ∈ K, w' b = w b) ∧ w' a < ρ2 := by
    by_contra hc
    refine absurd (pow_natDegree_le_abs_minpoly_coeff_zero K (nv hw) a ρ2 hρ2.le (fun w' g1 g2 => ?_)) (not_le.2 (hf ▸ h4))
    by_contra g3
    exact hc ⟨w', g1, g2, not_le.1 g3⟩
  obtain ⟨w'', hw''S, hw''⟩ := (hUe w' hw'1).1 hw'2
  have h5 : ∀ w3 ∈ S, w3 a ≤ ρ := fun w3 hw3 =>
    hlink (w3, w'') (Finset.mem_product.2 ⟨hw3, hw''S⟩) a ha (by rw [← hw'' a ha.1]; exact hw'3.le)
  have h6 : ∀ i, w (f.coeff i) ≤ ρ ^ (f.natDegree - i) := fun i => hf ▸ abs_minpoly_coeff_le_pow_of_forall_values_le K (nv hw) a ρ (fun w3 g1 g2 => by
    obtain ⟨w4, hw4S, hw4⟩ := (hUe w3 g1).1 g2
    rw [hw4 a ha.1]
    exact h5 w4 hw4S) i
  have h7 : ∀ i < f.natDegree, w1 (f.coeff i) ≤ ε' ^ d := fun i hi =>
    hL1 _ (hcK i) ((h6 i).trans ((pow_le_of_le_one hρ0.le hρ1 (by omega)).trans hρδ))
  have hw1a : w1 a ≤ 1 := hM w1 (nv hw1) hw1.1.le a ha
  have h8 : w1 a ^ f.natDegree ≤ ε' ^ d := by
    have g1 : aeval a f.eraseLead + a ^ f.natDegree = 0 := by
      have g2 := hf0
      rw [← eraseLead_add_C_mul_X_pow f, hfm.leadingCoeff, map_one, one_mul, map_add, map_pow, aeval_X] at g2
      exact g2
    have g3 : a ^ f.natDegree = -aeval a f.eraseLead := by linear_combination g1
    rw [← map_pow, g3, w1.map_neg]
    refine nonarchimedean_aeval_le_of_coeff_le K (nv hw1).1 f.eraseLead a _ (pow_nonneg hε0.le d) (fun i => ?_) hw1a
    rw [eraseLead_coeff]
    split_ifs with hi
    · simpa using pow_nonneg hε0.le d
    · rcases lt_or_gt_of_ne hi with hi | hi
      · exact h7 i hi
      · rw [coeff_eq_zero_of_natDegree_lt hi]
        simpa using pow_nonneg hε0.le d
  have h9 : w1 a ^ f.natDegree ≤ ε' ^ f.natDegree := h8.trans (pow_le_pow_of_le_one hε0.le hε1 hn)
  exact (le_of_pow_le_pow_left₀ hn0 hε0.le h9).trans hεε
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
