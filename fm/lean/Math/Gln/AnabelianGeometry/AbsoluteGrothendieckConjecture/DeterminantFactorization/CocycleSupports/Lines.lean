import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.LevelCharacters
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem exists_fin_ne_ne_of_three_le {n : ℕ} (hn : 3 ≤ n) (c c' : Fin n) : ∃ e : Fin n, e ≠ c ∧ e ≠ c' := by
  have : ∃ k : ℕ, k < 3 ∧ k ≠ c.val ∧ k ≠ c'.val := by
    by_cases h0 : 0 ≠ c.val ∧ 0 ≠ c'.val
    · exact ⟨0, by omega, h0.1, h0.2⟩
    by_cases h1 : 1 ≠ c.val ∧ 1 ≠ c'.val
    · exact ⟨1, by omega, h1.1, h1.2⟩
    exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨k, hk3, hkc, hkc'⟩ := this
  exact ⟨⟨k, by omega⟩, fun h => hkc (congrArg Fin.val h), fun h => hkc' (congrArg Fin.val h)⟩

theorem exists_dotProduct_separating_cusp {h n : ℕ} {x : Fin n → Fin h → ℤ_[p]} (hS : SpansSummandWithSumRelation p x) {c e : Fin n} (hce : c ≠ e) :
    ∃ l : Fin h → ℤ_[p], l ⬝ᵥ x c = 1 ∧ ∀ f, f ≠ c → f ≠ e → l ⬝ᵥ x f = 0 := by
  obtain ⟨l, hl⟩ := hS.2 (Pi.single c 1 - Pi.single e 1) (by simp [Finset.sum_sub_distrib])
  exact ⟨l, by rw [hl c]; simp [hce], fun f hfc hfe => by rw [hl f]; simp [hfc, hfe]⟩

theorem toZModPow_dotProduct_smul_cusp {h n : ℕ} (m : ℕ) (x : Fin n → Fin h → ℤ_[p]) (l : Fin h → ℤ_[p]) (c : Fin n)
    (j : ZMod (p ^ m)) :
    (fun i => PadicInt.toZModPow m (l i)) ⬝ᵥ (j • vectorModPow m x c) = j * PadicInt.toZModPow m (l ⬝ᵥ x c) := by
  rw [dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [vectorModPow, dotProduct, map_sum, map_mul]

theorem smul_cusp_left_injective {h n m : ℕ} {x : Fin n → Fin h → ℤ_[p]} (hS : SpansSummandWithSumRelation p x) (hn : 3 ≤ n) {c : Fin n}
    {j j' : ZMod (p ^ m)} (hj : j • vectorModPow m x c = j' • vectorModPow m x c) : j = j' := by
  obtain ⟨e, hec, -⟩ := exists_fin_ne_ne_of_three_le hn c c
  obtain ⟨l, hl1, -⟩ := exists_dotProduct_separating_cusp hS (Ne.symm hec)
  have e1 := congrArg (fun v => (fun i => PadicInt.toZModPow m (l i)) ⬝ᵥ v) hj
  simp only [toZModPow_dotProduct_smul_cusp, hl1, map_one, mul_one] at e1
  exact e1

theorem line_disj {h n m : ℕ} {x : Fin n → Fin h → ℤ_[p]} (hS : SpansSummandWithSumRelation p x) (hn : 3 ≤ n)
    {c c' : Fin n} (hcc : c ≠ c') {j j' : ZMod (p ^ m)} (hj : j • vectorModPow m x c = j' • vectorModPow m x c') :
    j = 0 := by
  obtain ⟨e, hec, hec'⟩ := exists_fin_ne_ne_of_three_le hn c c'
  obtain ⟨l, hl1, hl0⟩ := exists_dotProduct_separating_cusp hS (Ne.symm hec)
  have e1 := congrArg (fun v => (fun i => PadicInt.toZModPow m (l i)) ⬝ᵥ v) hj
  simp only [toZModPow_dotProduct_smul_cusp, hl1, hl0 c' (Ne.symm hcc) (Ne.symm hec'), map_one, map_zero, mul_one,
    mul_zero] at e1
  exact e1

theorem eq_zero_of_smul_cusp_eq_zero {h n m : ℕ} {x : Fin n → Fin h → ℤ_[p]} (hS : SpansSummandWithSumRelation p x) (hn : 3 ≤ n) {c : Fin n}
    {j : ZMod (p ^ m)} (hj : j • vectorModPow m x c = 0) : j = 0 :=
  smul_cusp_left_injective hS hn (by rw [hj, zero_smul])

theorem levelCharacter_fin_one {m : ℕ} (z : ℂ_[p]) (a : Fin 1 → ZMod (p ^ m)) :
    levelMonomial ![z] a = z ^ (a 0).val := by
  unfold levelMonomial
  rw [Fin.prod_univ_one, Matrix.cons_val_zero]

theorem ev_push_row_eq_ev_levelMonomial (hEV : GroupRingEvaluationRules p) {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1)
    (v : Fin h → ℤ_[p]) (g : padicIntMvPowerSeries p 1) :
    ev p ξ (push p ![v] g) = ev p ![levelMonomial ξ (fun i => PadicInt.toZModPow m (v i))] g := by
  rw [((hEV h).2.2 m ξ hξ).2.2.1]
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp only [Matrix.cons_val_zero]
  exact ev_grp hEV hξ v

theorem sum_levelCoeff_eq_constantCoeff (hEV : GroupRingEvaluationRules p) {h m : ℕ} (f : padicIntMvPowerSeries p h) :
    ∑ b : Fin h → ZMod (p ^ m), levelCoeff₂ m f b = constantCoeff f := by
  have h1 : ∀ i, (1 : Fin h → ℂ_[p]) i ^ p ^ m = 1 := fun i => by simp
  have e := ev_eq_sum_levelCoeff_mul_levelMonomial f h1
  rw [(hEV h).1] at e
  have hmo : ∀ b : Fin h → ZMod (p ^ m), levelMonomial (1 : Fin h → ℂ_[p]) b = 1 := fun b => by
    simp [levelMonomial]
  simp only [hmo, mul_one] at e
  apply padicIntToComplexPadic_injective
  rw [e]
  simp only [padicIntToComplexPadic, map_sum]

theorem zero_of_co (hp2 : p ≠ 2) (hEV : GroupRingEvaluationRules p) {h : ℕ} (g : padicIntMvPowerSeries p h)
    (hg : ∀ m b, levelCoeff₂ m g b = 0) : g = 0 :=
  (hEV h).2.1 hp2 g fun ξ ⟨m, hξ⟩ => by
    rw [ev_eq_sum_levelCoeff_mul_levelMonomial g hξ]
    simp [hg]

theorem levelCoeff_sum_push (hEV : GroupRingEvaluationRules p) {h n m : ℕ} (x : Fin n → Fin h → ℤ_[p]) (g : Fin n → padicIntMvPowerSeries p 1) :
    levelCoeff₂ m (∑ c, push p ![x c] (g c)) = fun b => ∑ c, ∑ a : Fin 1 → ZMod (p ^ m),
      if a 0 • vectorModPow m x c = b then levelCoeff₂ m (g c) a else 0 := by
  refine levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => ?_
  obtain ⟨E, hE, -, -⟩ := ((hEV h).2.2 m ξ hξ).1
  rw [← hE, map_sum]
  simp only [hE]
  have e1 : ∀ c, ev p ξ (push p ![x c] (g c)) =
      ∑ a, padicIntToComplexPadic p (levelCoeff₂ m (g c) a) * levelMonomial ξ (a 0 • vectorModPow m x c) := fun c => by
    rw [ev_push_row_eq_ev_levelMonomial hEV hξ]
    change ev p ![levelMonomial ξ (vectorModPow m x c)] (g c) = _
    rw [ev_eq_sum_levelCoeff_mul_levelMonomial (ξ := ![levelMonomial ξ (vectorModPow m x c)]) (g c)
      (fun i => by rw [Fin.fin_one_eq_zero i]; exact levelCharacter_pow_prime_pow_eq_one hξ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [levelCharacter_fin_one, levelCharacter_pow_val_eq_smul hξ]
  simp only [e1]
  rw [sum_eq_fourier_sum_supported_on_lines]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [padicIntToComplexPadic, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
