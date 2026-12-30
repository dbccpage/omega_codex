import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.Units
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
namespace AbsoluteGrothendieck.DeterminantFactorization.PeriodAssociativity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem exists_eval_eq_zpow_of_sum_eq_zero (hE : GroupRingEvaluationRules p) {h n : ℕ} {x : Fin n → Fin h → ℤ_[p]} (hx : SpansSummandWithSumRelation p x) {k : ℕ} {ζ : ℂ_[p]}
    (hζ : ζ ^ p ^ k = 1) (t : Fin n → ℤ) (ht : ∑ c, t c = 0) :
    ∃ ξ : Fin h → ℂ_[p], (∀ i, ξ i ^ p ^ k = 1) ∧ ∀ c, ev p ξ (grp p (x c)) = ζ ^ t c := by
  obtain ⟨l, hl⟩ := hx.2 (fun c => (t c : ℤ_[p])) (by rw [← Int.cast_sum, ht, Int.cast_zero])
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h0 : ζ ≠ 0 := fun h => by
    rw [h, zero_pow (NeZero.ne _)] at hζ
    exact zero_ne_one hζ
  have hξ : ∀ i, (ζ ^ (PadicInt.toZModPow k (l i)).val) ^ p ^ k = 1 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  refine ⟨_, hξ, fun c => ?_⟩
  rw [((hE h).2.2 k _ hξ).2.1]
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, ← zpow_natCast]
  have e : ((((∑ i, (PadicInt.toZModPow k (l i)).val * (PadicInt.toZModPow k (x c i)).val : ℕ) : ℤ)) : ZMod (p ^ k)) =
      (t c : ZMod (p ^ k)) := by
    have := congrArg (PadicInt.toZModPow k) (hl c)
    simp only [dotProduct, map_sum, map_mul, map_intCast] at this
    simp [this]
  obtain ⟨r, hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  rw [eq_add_of_sub_eq hr, zpow_add₀ h0, _root_.zpow_mul, _root_.zpow_natCast ζ (p ^ k), hζ, _root_.one_zpow, one_mul]

theorem integralWeightSums_of_eval (hE : GroupRingEvaluationRules p) : IntegralWeightSums p := by
  intro h n x φ hn hx hφ hZ
  have three : ∀ ζ ζ' : ℂ_[p], Tor p ![ζ, ζ'] → ∀ e e' e'' : Fin n, e ≠ e' → e ≠ e'' → e' ≠ e'' →
      ∃ k : ℤ, φ e ζ + φ e' ζ' + φ e'' (ζ * ζ')⁻¹ = k := by
    rintro ζ ζ' ⟨k, hk⟩ e e' e'' h1 h2 h3
    obtain ⟨ξ, a1, a2⟩ := exists_eval_eq_zpow_of_sum_eq_zero hE hx (ζ := ζ) (hk 0) (Pi.single e 1 - Pi.single e'' 1)
      (by simp [Finset.sum_sub_distrib])
    obtain ⟨η, b1, b2⟩ := exists_eval_eq_zpow_of_sum_eq_zero hE hx (ζ := ζ') (hk 1) (Pi.single e' 1 - Pi.single e'' 1)
      (by simp [Finset.sum_sub_distrib])
    have c1 : ∀ i, (ξ * η) i ^ p ^ k = 1 := fun i => by rw [Pi.mul_apply, mul_pow, a1, b1, mul_one]
    have c2 : ∀ c, ev p (ξ * η) (grp p (x c)) = ζ ^ (Pi.single e 1 - Pi.single e'' 1 : Fin n → ℤ) c *
        ζ' ^ (Pi.single e' 1 - Pi.single e'' 1 : Fin n → ℤ) c := fun c => by
      rw [← a2, ← b2, ((hE h).2.2 k _ c1).2.1, ((hE h).2.2 k _ a1).2.1, ((hE h).2.2 k _ b1).2.1,
        ← Finset.prod_mul_distrib]
      simp only [Pi.mul_apply, mul_pow]
    obtain ⟨r, hr⟩ := hZ _ ⟨k, c1⟩
    refine ⟨r, hr ▸ ?_⟩
    simp only [cuspWeightSum, c2]
    rw [← Finset.sum_subset (Finset.subset_univ {e, e', e''}) fun c _ hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp [hc.1, hc.2.1, hc.2.2, hφ], Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3]
    simp [h1, h2, h3, h1.symm, h2.symm, h3.symm, add_assoc, mul_comm]
  have third : ∀ e e' : Fin n, ∃ e'' : Fin n, e ≠ e'' ∧ e' ≠ e'' := fun e e' => by
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {e, e'}) (t := (Finset.univ : Finset (Fin n)))
      (Finset.card_le_two.trans_lt (by simpa using (by omega : 2 < n)))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, Ne.symm hc.1, Ne.symm hc.2⟩
  have two : ∀ (ζ : ℂ_[p]) (k : ℕ), ζ ^ p ^ k = 1 → ∀ e e' : Fin n, e ≠ e' → ∃ r : ℤ, φ e ζ + φ e' ζ⁻¹ = r := by
    intro ζ k hk e e' h1
    obtain ⟨c, h2, h3⟩ := third e e'
    simpa [hφ] using three ζ 1 ⟨k, fun i => by fin_cases i <;> simp [hk]⟩ e c e' h2 h1 h3.symm
  rintro ζ ζ' ⟨k, hk⟩ e e'
  refine ⟨two ζ k (hk 0) e e', three ζ ζ' ⟨k, hk⟩ e e', ?_⟩
  obtain ⟨c, h2, h3⟩ := third e e'
  obtain ⟨r, hr⟩ := two ζ k (hk 0) e c h2
  obtain ⟨s, hs⟩ := two ζ k (hk 0) e' c h3
  exact ⟨r - s, by push_cast; linear_combination hr - hs⟩

theorem abel_of (hD : DeterminantStatement p) (hF : FactorisationProperty p) : AbelRelationForCocycles p := by
  intro hLT H0 F _ _ _ _ _ _ ρ g n α β x hM hNS V g' n' α' β' y hV hMS hC hn d b hb
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨H1, h1, ρ1, hρ, hM1, hZ, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup p H0 F ρ g n α β x hM V g' n' α' β' y hV hMS hC
  obtain ⟨⟨a, U, yv, hFox, hCo⟩, hall⟩ := hD H1 V ρ1 g' n' α' β' y hM1 (hZ (cuspSupportOfNoStableClass_holds p H0 F ρ g n α β x hM hNS)) d b hb
  obtain ⟨H, w, c, φ, hH, hdet, hDD, -⟩ := hall a U yv hFox hCo
  exact ⟨H1, h1, ρ1, a, U, yv, H, w, c, hρ, hFox, hCo, hDD.1.1, hH, hdet, hDD.2.2.1,
    hF hM.1.1 hLT d n' H a yv c φ hn hDD⟩
end
end AbsoluteGrothendieck.DeterminantFactorization.PeriodAssociativity
