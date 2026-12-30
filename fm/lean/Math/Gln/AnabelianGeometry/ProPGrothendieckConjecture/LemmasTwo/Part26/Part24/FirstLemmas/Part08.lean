import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part27

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition LayerProPTower)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
theorem gm_of (st : B.ST) : SectionAuxiliaryStatement := fun q a c₀ h₀ => by
  obtain ⟨c', c'1, G⟩ := CurveTowers.T.K.inertiaConsequence_gm q a c₀ h₀
  have T : Tendsto (fun x : ℝ => x ^ q ^ a) (𝓝[<] 1) (𝓝 1) := by simpa using ((continuous_pow (q ^ a)).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  obtain ⟨c₁, ⟨h1, h2⟩, h3⟩ := (((T.eventually (lt_mem_nhds h₀)).and ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] (1 : ℝ)) (𝓝 1)).eventually (lt_mem_nhds zero_lt_one))).and self_mem_nhdsWithin).exists
  refine ⟨max c' c₁, max_lt c'1 h3, ?_⟩
  intro p hp X J _ v ζ r N U z kN nU nN fk hj e
  subst e
  obtain ⟨s, D', N', x', hD, hN, sm, fr⟩ := xa_fr st X J v ζ N U z kN nU nN fk fun j => ⟨(hj j).1, (hj j).2.2.1, (hj j).2.2.2⟩
  have nv := fun j => (hj j).1
  have r0 := fun j => (hj j).2.1
  obtain ⟨g1, g2⟩ := fr r r0 _ G rfl
  refine ⟨fun j => (show v j p ≤ c' by have := g1 j; rwa [proPTowerAbsoluteValue_apply, map_natCast] at this).trans (le_max_left _ _), fun n ξ hξ => ?_⟩
  choose O' e' η a1 a2 a3 a4 using fun i k => xa_ap z hD hN nv sm (hξ i k) (fun j => c₀ * r j) (xa_pos z (hξ i k))
  have bξ : ∀ i k j, v j (ξ i k) ≤ r j := fun i k j => let ⟨_, _, _, _, _, h⟩ := hξ i k; (h j).1
  have bη : ∀ i k j, v j (s.ι (η i k)) ≤ r j := fun i k j => by
    have := (nv j).1 (s.ι (η i k) - ξ i k) (ξ i k)
    rw [sub_add_cancel] at this
    exact this.trans (max_le ((a3 i k j).le.trans (mul_le_of_le_one_left (r0 j).le h₀.le)) (bξ i k j))
  obtain ⟨μ, mμ, hμ⟩ := g2 n η fun i k => ⟨O' i k, e' i k, a1 i k, fun _ _ => Subgroup.mem_top _, a2 i k, fun j => ⟨bη i k j, a4 i k j⟩⟩
  obtain ⟨O, e, b1, b2, b3, b4⟩ := xa_up z hD hN mμ
  refine ⟨s.ι μ, ⟨O, e, b1, b2, b3, fun j => ⟨(b4 j).1, (b4 j).2.1, (b4 j).2.2.mono fun m w y ky => (w y ky).trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (r0 j).le)⟩⟩, fun j => ?_⟩
  have c'0 : 0 < c' := (H.val_prime_pos_and_lt_one (proPTowerAbsoluteValue_normalized s (nv j))).1.trans_le (g1 j)
  have B0 : 0 ≤ (max c' c₁ * r j) ^ p ^ a := pow_nonneg (mul_nonneg (le_max_of_le_left c'0.le) (r0 j).le) _
  have e1 : v j (s.ι μ ^ p ^ a - ∑ i, ∏ k, s.ι (η i k)) ≤ (max c' c₁ * r j) ^ p ^ a := by
    have := hμ j
    rw [proPTowerAbsoluteValue_apply, map_sub, map_pow, map_sum] at this
    simp only [map_prod] at this
    exact this.trans (pow_le_pow_left₀ (mul_nonneg c'0.le (r0 j).le) (mul_le_mul_of_nonneg_right (le_max_left _ _) (r0 j).le) _)
  have e2 : v j (∑ i, ∏ k, s.ι (η i k) - ∑ i, ∏ k, ξ i k) ≤ (max c' c₁ * r j) ^ p ^ a := by
    rw [← Finset.sum_sub_distrib]
    refine xa_sum (nv j).1 B0 _ _ fun i _ => ?_
    have c00 : 0 ≤ c₀ := ((mul_pos_iff_of_pos_right (r0 j)).1 (xa_pos z (hξ i ⟨0, pow_pos hp.out.pos a⟩) j)).le
    have := xa_prod (nv j).1 (r0 j).le c00 Finset.univ (fun k => s.ι (η i k)) (fun k => ξ i k) (fun k => bη i k j) (fun k => bξ i k j) fun k => (a3 i k j).le
    rw [Finset.card_univ, Fintype.card_fin] at this
    refine this.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (h1.le.trans (pow_le_pow_left₀ h2.le (le_max_right _ _) _)) (pow_nonneg (r0 j).le _)
  have := (nv j).1 (s.ι μ ^ p ^ a - ∑ i, ∏ k, s.ι (η i k)) (∑ i, ∏ k, s.ι (η i k) - ∑ i, ∏ k, ξ i k)
  rw [sub_add_sub_cancel] at this
  exact this.trans (max_le e1 e2)
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
