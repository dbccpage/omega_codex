import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.CharacterDiscRestriction.UnitBall

namespace AbsoluteGrothendieck.ConstantClassPlane.Ona
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
open Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem exists_levelNorm_pow_le_geometric (D : PB p h) {n : ℕ} {x : IteratedPowerSeries D.K} (hx : x ∈ levelUnitBall D n) {N : ℕ} (hN : 0 < N)
    (hs : D.gn n (x ^ N) < 1) :
    ∃ t : ℝ, t < 1 ∧ ∀ r, t ≤ r → 0 < r → r ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ k, D.gn n (x ^ k) ≤ C * r ^ k := by
  have h0 := D.componentNorm_nonneg n (x ^ N)
  refine ⟨D.gn n (x ^ N) ^ (N : ℝ)⁻¹, Real.rpow_lt_one h0 hs (by positivity), fun r ht hr h1 => ?_⟩
  have hθ : D.gn n (x ^ N) ≤ r ^ N := by
    rw [← Real.rpow_inv_natCast_pow h0 hN.ne']
    exact pow_le_pow_left₀ (by positivity) ht N
  refine ⟨(r ^ N)⁻¹, by positivity, fun k => ?_⟩
  have a1 := levelRing_top_of_mem_levelUnitBall D (pow_mem hx N)
  have a2 := pow_mem hx (k % N)
  have e : x ^ k = (x ^ N) ^ (k / N) * x ^ (k % N) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have e' : r ^ k = (r ^ N) ^ (k / N) * r ^ (k % N) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have b1 : D.gn n (x ^ k) ≤ (r ^ N) ^ (k / N) := by
    rw [e]
    refine (D.componentNorm_mul_le (D.lp_A_pow le_top a1 _) (levelRing_top_of_mem_levelUnitBall D a2)).trans ?_
    refine (mul_le_of_le_one_right (D.componentNorm_nonneg n _) a2.2).trans ?_
    exact (gn_pow_le D a1 _).trans (pow_le_pow_left₀ h0 hθ _)
  have b2 : r ^ N ≤ r ^ (k % N) := pow_le_pow_of_le_one hr.le h1 (Nat.mod_lt k hN).le
  rw [e', inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact mul_le_mul b1 b2 (by positivity) (by positivity)

theorem exists_admissibleNormRadius_ge {t : ℝ} (ht : t < 1) : ∃ r ∈ admissibleNormRadii ℂ_[p] p, t ≤ r ∧ 0 < r := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have hs0 : 0 < (p : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  set t' := max t ((p : ℝ) ^ (-(1 / 2 : ℝ))) with ht'
  have h1 : t' < 1 := max_lt ht hs
  have h0 : 0 < t' := lt_max_of_lt_right hs0
  have hn : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (GaussFieldAbelConverse.zc p) p, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, PadicInt.norm_p]
  have hlt : ∀ m : ℕ, ∃ a : ℂ_[p], ‖a‖ ^ (m + 1) = (p : ℝ)⁻¹ := fun m => by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (Nat.succ_pos m)
    exact ⟨a, by rw [← norm_pow, ha, hn]⟩
  have hq : Tendsto (fun u : ℝ => (p : ℝ) ^ u) (𝓝 0) (𝓝 1) := by
    simpa using (Real.continuousAt_const_rpow (a := (p : ℝ)) (b := 0) (by positivity)).tendsto
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (p : ℝ)⁻¹ by positivity) h1
  obtain ⟨a, ha⟩ := hlt m
  have h2 : t' ^ (m + 1) < ‖a‖ ^ (m + 1) := by
    rw [ha]; exact (pow_le_pow_of_le_one h0.le h1.le (Nat.le_succ m)).trans_lt hm
  have h3 : t' < ‖a‖ := lt_of_pow_lt_pow_left₀ _ (norm_nonneg a) h2
  have h4 : ‖a‖ < 1 := by
    rw [← pow_lt_one_iff_of_nonneg (norm_nonneg a) (Nat.succ_ne_zero m), ha]
    exact inv_lt_one_of_one_lt₀ hp1
  exact ⟨‖a‖, ⟨(le_max_right _ _).trans h3.le, h4, a, rfl⟩, (le_max_left _ _).trans h3.le, h0.trans h3⟩

theorem exists_levelNorm_monomial_le_geometric (D : PB p h) (n : ℕ) : ∃ r ∈ admissibleNormRadii ℂ_[p] p, 0 < r ∧ ∃ C : ℝ, ∀ I : Fin h →₀ ℕ,
    D.gn n (∏ i, (D.br (Pi.single i 1) - 1) ^ I i) ≤ C * ∏ i, r ^ I i := by
  have h1 := fun i : Fin h => exists_levelNorm_groupLike_sub_one_pow_lt_one D n (Pi.single i 1)
  choose N hN hs using h1
  choose t ht hg using fun i => exists_levelNorm_pow_le_geometric D (groupLike_sub_one_mem_levelUnitBall D n _) (hN i) (hs i)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (insert (0 : ℝ) (Finset.univ.image t)) id ⟨0, by simp⟩
  have hm1 : m < 1 := by
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact zero_lt_one
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm; exact ht i
  obtain ⟨r, hr, hmr, hr0⟩ := exists_admissibleNormRadius_ge (p := p) hm1
  choose C hC0 hC using fun i => hg i r ((hmax (t i) (by simp)).trans hmr) hr0 hr.2.1.le
  refine ⟨r, hr, hr0, ∏ i, C i, fun I => ?_⟩
  rw [← Finset.prod_mul_distrib]
  induction (Finset.univ : Finset (Fin h)) using Finset.induction_on with
  | empty => simp [D.componentNorm_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine (D.componentNorm_mul_le (levelRing_top_of_mem_levelUnitBall D (pow_mem (groupLike_sub_one_mem_levelUnitBall D n _) _))
      (levelRing_top_of_mem_levelUnitBall D (prod_mem fun j _ => pow_mem (groupLike_sub_one_mem_levelUnitBall D n _) _))).trans ?_
    exact mul_le_mul (hC i _) ih (D.componentNorm_nonneg n _) (mul_nonneg (hC0 i) (by positivity))

end
end AbsoluteGrothendieck.ConstantClassPlane.Ona
