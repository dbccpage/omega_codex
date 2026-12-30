import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements
import Gln.ZilberPink.SiegelEffective.Assembly.EffectiveBound

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P
open SiegelZilberPink SiegelZilberPink.MumfordTateComplexityBound SiegelZilberPinkAssembly Matrix Complex IntermediateField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem SmallAdmissibleAlgebra.key (g7 : G7) {g M R₀ : ℕ} (hR : SiegelEffective.Big R₀) (hκ : g ≤ R₀) (est : SiegelEffective.TateComplexityEstimateAt g M R₀) (lt : SiegelEffective.TightIdealReductionAt g M R₀)
    (ht : SiegelEffective.HeightBoundAt g M R₀) : ∃ b ≤ SiegelEffective.E 2 R₀, ∀ (τ : Pt g) k, ThetaPointInField M k τ →
      ∃ N, HasDerivedComplexity τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ SiegelEffective.powerTower (99 * r) R₀ ∧ ∀ (τ : Pt g) k, ThetaPointInField M k τ → Module.finrank ℚ (mt τ) < r →
      ∃ N, HasDerivedComplexity τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, ea⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := g9x a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, SiegelEffective.tw_step hR (by
        rw [ea]; have := SiegelEffective.le_tw (99 * r) R₀; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num), fun τ k hk hr => ?_⟩
      clear β
      have e := (g7 g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, np, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := est τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow' (by positivity)
          (add_le_pow p2 (add_le_pow p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((g7 g τ hk.1).2.2.2.2 𝔫 np nm nn) nm n0 nd
        obtain ⟨N₁, c1, b1⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow' (by positivity) (add_le_pow p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast b1).trans
          (pow_le_pow' (by positivity) (add_le_pow p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((pow_le_pow' (by positivity)
          (add_le_pow p2 (add_le_pow p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (Mat g ℚ) + 1)
  replace β := β.trans (SiegelEffective.tw_le_E2 (SiegelEffective.step0 hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num)))
  exact ⟨b, β, fun τ k hk => key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (mt τ).toSubmodule))⟩

open SiegelEffective in
theorem auxiliaryClaim (num : NumericalBounds₂) : ComplexityDegreeBound₂ := by
  intro g R k τ s f o
  obtain ⟨q1, q2, q3⟩ := s.2 g le_rfl
  have hM : 0 < lev g := Nat.factorial_pos _
  have gd := good_holds g _ hM dvd_rfl
  have kk : E 80 (E 20 (lev g)) ≤ R := by
    rw [E_E]
    exact ((E_le_ack (lt_ack_right 5 _).le _).trans (ack_le_ack le_rfl (by norm_num))).trans q1
  clear q1
  generalize lev g = M at hM gd kk
  generalize E 20 M = b at gd kk
  have bg := gd.big
  obtain ⟨e1, e2⟩ := effectiveEstimate_of J.frame3 lemNn g M b gd
  have lv : SiegelHeightBound.IsGoodLevelWithMarking g M := ⟨dvd_trans ⟨4, rfl⟩ gd.dvd, ⟨_, gd.lvl, J.mem_iff_quarterCondition g M hM⟩, gd.gal, _, e1⟩
  have h := J.htn g M _ lv ⟨gd.mono (le_E 30 b), e1, (rest.eqn (thetaRelationsFinitelyGenerated_of_open ⟨⟩) rest.cut g M b gd lv).mono (up le_rfl)⟩
  rw [E_E] at h
  obtain ⟨β, hβ, key⟩ := SmallAdmissibleAlgebra.key (mumfordTateComplexity_lemma_7 ⟨⟩) (bg.E _) (up0 _ gd.g_le) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_E] at hβ
  replace hβ : β ≤ R := (up hβ).trans kk
  obtain ⟨C, hC, t4⟩ := T.t4n L2_holds (mumfordTateComplexity_aux_lemma_1 ⟨⟩) (leaves.hF1 leaves.hC1) g M _ _ gd.base hM b bg gd.le.1 gd.le.2
  have c8 : 8 * M ^ 2 * C ≤ R := le_trans (up (step (k := 1) bg
    (Le.mul (Le.mul Le.num (Le.pow (Le.atom (up0 1 gd.le.1)) Le.num)) (Le.atom hC)))) kk
  clear kk h e1 e2 hC
  have pr := isPrimitiveRoot_ex_eight_mul_sq hM
  have zi : IsIntegral ℚ _ := (pr.isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional zi
  have dz : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ 8 * M ^ 2 := by
    rw [adjoin.finrank zi, ← Polynomial.cyclotomic_eq_minpoly_rat pr (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain ⟨k₁, a, d₁⟩ := t4 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance
    (le_sup_left (b := k) (mem_adjoin_simple_self _ _)) fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := o.2 σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  have d₂ : Module.finrank ℚ k₁ ≤ pw 1 R (Module.finrank ℚ k) := by
    refine le_trans ?_ ((num.2.1 0 R _ s.1).2.2 R le_rfl).1
    rw [Finset.card_singleton, mul_one] at d₁
    refine (d₁.trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ dz)))).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (c8.trans ((Nat.le_mul_self R).trans (Nat.lt_pow_self (by norm_num)).le))
  obtain ⟨N, cN, hN⟩ := key τ k₁ a
  replace hN : N ≤ pw 2 R (Module.finrank ℚ k) := (hN.trans (Nat.pow_le_pow_right (by omega) hβ)).trans
    (num.1 0 1 2 R _ _ s.1 (by omega) (by omega) d₂)
  obtain ⟨γ, hγ⟩ := gd.red.1 τ o.1
  have rd := gd.red.2.1 _ hγ
  obtain ⟨𝔥, a1, a2⟩ := (mumfordTateComplexity_lemma_4 ⟨⟩ g γ τ).1 N cN
  have rp : (0 : ℝ) < SiegelZilberPink.N.red g := by exact_mod_cast SiegelZilberPink.N.red_pos g
  obtain ⟨κ, hκ, g6⟩ := g6n L5_holds effectiveProjectorSizeBound_holds g _ (one_div_pos.2 rp) R s.1 (by omega)
    (by rw [one_div, inv_inv]; exact_mod_cast q2)
  have l : (N + 2) ^ κ ≤ pw 16 R (Module.finrank ℚ k) := (Nat.pow_le_pow_right (by omega) hκ).trans
    (num.1 13 2 16 R _ _ s.1 (by omega) (by omega) hN)
  refine ⟨γ, 𝔥, rd, a1, fun x m => Submodule.span_mono ?_
    ((g6 𝔥 _ ((specialDomainsAdmissible_holds g _).2.1 𝔥 a1.1).1).1 N rd a2 m)⟩
  rintro y ⟨y1, z, y2, y3⟩
  exact ⟨y1, z, y2, fun i j => (y3 i j).trans (by exact_mod_cast l)⟩

end AbelianUniformBounds.P
