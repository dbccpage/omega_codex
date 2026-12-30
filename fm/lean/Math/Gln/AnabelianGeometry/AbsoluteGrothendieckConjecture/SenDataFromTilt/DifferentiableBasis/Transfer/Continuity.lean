import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.Congruence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.DensePowers

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem mul_col_le {I : Type} {a b : I → I → ℂ_[p]} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (i j : I) (hA : ∀ k, ‖a i k‖ ≤ A) (hB : ∀ k, ‖b k j‖ ≤ B) : ‖tsumMatrixMul a b i j‖ ≤ A * B := by
  unfold tsumMatrixMul
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg hA0 hB0)
    fun k => (norm_mul_le _ _).trans (mul_le_mul (hA k) (hB k) (norm_nonneg _) hA0)

theorem continuous_baseGaloisGroup_orbit (x : ℂ_[p]) : Continuous fun σ : baseGaloisGroup p => σ • x :=
  sub_orbit_cont (padicInertiaSubgroup p) x

theorem eventually_forall_norm_smul_sub_smul_lt {I : Type} (x : I → ℂ_[p]) (hx : Tendsto x cofinite (𝓝 0)) (σ0 : baseGaloisGroup p)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ σ in 𝓝 σ0, ∀ k, ‖σ • x k - σ0 • x k‖ < ε := by
  have hfin : {k | ¬ ‖x k‖ < ε}.Finite := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.mp hx).eventually (gt_mem_nhds hε)
    exact Filter.eventually_cofinite.mp h
  have hF : ∀ᶠ σ in 𝓝 σ0, ∀ k ∈ {k | ¬ ‖x k‖ < ε}, ‖σ • x k - σ0 • x k‖ < ε := by
    refine (hfin.eventually_all).mpr (fun k _ => ?_)
    have hc := (continuous_baseGaloisGroup_orbit (x k)).continuousAt (x := σ0)
    have := (Metric.tendsto_nhds.mp hc) ε hε
    filter_upwards [this] with σ hσ
    rwa [dist_eq_norm] at hσ
  filter_upwards [hF] with σ hσ
  intro k
  by_cases hk : ‖x k‖ < ε
  · refine lt_of_le_of_lt ?_ hk
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_baseGaloisGroup_smul]
    · rw [norm_neg, norm_baseGaloisGroup_smul]
  · exact hσ k hk

section W

variable {I : Type} [Nonempty I] {H : Subgroup (baseGaloisGroup p)} {Un : baseGaloisGroup p → I → I → ℂ_[p]}

theorem cocycleRingElem_cont (hU : isIntegralContinuousCocycle p H Un) {σ0 : baseGaloisGroup p} (hσ0 : σ0 ∈ H) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝[(H : Set (baseGaloisGroup p))] σ0, ‖cocycleRingElem H Un hU σ - cocycleRingElem H Un hU σ0‖ < ε := by
  have ht : Tendsto (fun σ => σ0⁻¹ * σ) (𝓝[(H : Set (baseGaloisGroup p))] σ0)
      (𝓝[(H : Set (baseGaloisGroup p))] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun σ : baseGaloisGroup p => σ0⁻¹ * σ := continuous_const.mul continuous_id
      have := hc.tendsto σ0
      simp only [inv_mul_cancel] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact mul_mem (inv_mem hσ0) hσ
  have h2 := (hU.2.2.comp ht).eventually (gt_mem_nhds hε)
  filter_upwards [h2, self_mem_nhdsWithin] with σ hσ hσH
  have hτ : σ0⁻¹ * σ ∈ H := mul_mem (inv_mem hσ0) hσH
  have e : cocycleRingElem H Un hU σ = cocycleRingElem H Un hU σ0 * entrywiseGaloisRingHom σ0 (cocycleRingElem H Un hU (σ0⁻¹ * σ)) := by
    rw [← cocycleRingElem_mul hU hσ0 hτ, mul_inv_cancel_left]
  rw [e]
  have e2 : cocycleRingElem H Un hU σ0 * entrywiseGaloisRingHom σ0 (cocycleRingElem H Un hU (σ0⁻¹ * σ)) - cocycleRingElem H Un hU σ0 =
      cocycleRingElem H Un hU σ0 * entrywiseGaloisRingHom σ0 (cocycleRingElem H Un hU (σ0⁻¹ * σ) - 1) := by
    rw [map_sub, map_one, mul_sub, mul_one]
  rw [e2]
  calc ‖cocycleRingElem H Un hU σ0 * entrywiseGaloisRingHom σ0 (cocycleRingElem H Un hU (σ0⁻¹ * σ) - 1)‖
      ≤ ‖cocycleRingElem H Un hU σ0‖ * ‖entrywiseGaloisRingHom σ0 (cocycleRingElem H Un hU (σ0⁻¹ * σ) - 1)‖ := norm_mul_le _ _
    _ ≤ 1 * ‖cocycleRingElem H Un hU (σ0⁻¹ * σ) - 1‖ := by
        rw [entrywiseGaloisRingHom_norm]; exact mul_le_mul_of_nonneg_right (cocycleRingElem_norm_le hU σ0) (norm_nonneg _)
    _ < ε := by
        rw [one_mul, nullColMatrix_norm_eq, nullColMatrix_val_sub, cocycleRingElem_val hU hτ]
        exact hσ

theorem twistedCocycleElem_cont (hU : isIntegralContinuousCocycle p H Un) {bt bpp : nullColMatrix ℂ_[p] I} (hbpp : ‖bpp‖ ≤ 1)
    (hbt : ‖bt‖ ≤ 1) (i j : I) :
    ContinuousOn (fun σ => (twistedCocycleElem H Un hU bt bpp σ).1 i j) (H : Set (baseGaloisGroup p)) := by
  intro σ0 hσ0
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [cocycleRingElem_cont hU hσ0 hε2,
    nhdsWithin_le_nhds (eventually_forall_norm_smul_sub_smul_lt (fun k => bt.1 k j) (bt.2.2 j) σ0 hε2)] with σ h1 h2
  rw [dist_eq_norm]
  set D := cocycleRingElem H Un hU σ * entrywiseGaloisRingHom σ bt - cocycleRingElem H Un hU σ0 * entrywiseGaloisRingHom σ0 bt with hD
  have hDe : D = (cocycleRingElem H Un hU σ - cocycleRingElem H Un hU σ0) * entrywiseGaloisRingHom σ bt +
      cocycleRingElem H Un hU σ0 * (entrywiseGaloisRingHom σ bt - entrywiseGaloisRingHom σ0 bt) := by rw [hD]; noncomm_ring
  have hDcol : ∀ l, ‖D.1 l j‖ ≤ ε / 2 := by
    intro l
    rw [hDe, nullColMatrix_val_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [nullColMatrix_val_mul]
      calc ‖tsumMatrixMul (cocycleRingElem H Un hU σ - cocycleRingElem H Un hU σ0).1 (entrywiseGaloisRingHom σ bt).1 l j‖
          ≤ (ε / 2) * 1 := by
            refine mul_col_le hε2.le zero_le_one l j (fun k => ?_) (fun k => ?_)
            · exact (nullColMatrix_norm_entry_le _ l k).trans h1.le
            · exact (nullColMatrix_norm_entry_le _ k j).trans (by rw [entrywiseGaloisRingHom_norm]; exact hbt)
        _ = ε / 2 := mul_one _
    · rw [nullColMatrix_val_mul]
      calc ‖tsumMatrixMul (cocycleRingElem H Un hU σ0).1 (entrywiseGaloisRingHom σ bt - entrywiseGaloisRingHom σ0 bt).1 l j‖
          ≤ 1 * (ε / 2) := by
            refine mul_col_le zero_le_one hε2.le l j (fun k => ?_) (fun k => ?_)
            · exact (nullColMatrix_norm_entry_le _ l k).trans (cocycleRingElem_norm_le hU σ0)
            · rw [nullColMatrix_val_sub, entrywiseGaloisRingHom_val, entrywiseGaloisRingHom_val]
              exact (h2 k).le
        _ = ε / 2 := one_mul _
  have e : (twistedCocycleElem H Un hU bt bpp σ).1 i j - (twistedCocycleElem H Un hU bt bpp σ0).1 i j =
      (bpp * D).1 i j := by
    rw [hD, mul_sub]; unfold twistedCocycleElem; rfl
  rw [e, nullColMatrix_val_mul]
  calc ‖tsumMatrixMul bpp.1 D.1 i j‖ ≤ 1 * (ε / 2) :=
        mul_col_le zero_le_one hε2.le i j (fun k => (nullColMatrix_norm_entry_le _ i k).trans hbpp) hDcol
    _ < ε := by linarith

theorem isClosed_norm_twistedCocycleElem_sub_one_le (hU : isIntegralContinuousCocycle p H Un) {bt bpp : nullColMatrix ℂ_[p] I} (hbpp : ‖bpp‖ ≤ 1)
    (hbt : ‖bt‖ ≤ 1) {H' : Subgroup (baseGaloisGroup p)} (hH' : IsClosed (H' : Set (baseGaloisGroup p)))
    (hH'H : H' ≤ H) {c : ℝ} (hc : 0 ≤ c) :
    IsClosed {σ | σ ∈ H' ∧ ‖twistedCocycleElem H Un hU bt bpp σ - 1‖ ≤ c} := by
  have e : {σ | σ ∈ H' ∧ ‖twistedCocycleElem H Un hU bt bpp σ - 1‖ ≤ c} =
      (H' : Set (baseGaloisGroup p)) ∩ ⋂ (i : I) (j : I),
        ((H' : Set (baseGaloisGroup p)) ∩ (fun σ => (twistedCocycleElem H Un hU bt bpp σ).1 i j - infiniteIdentityMatrix i j) ⁻¹'
          Metric.closedBall 0 c) := by
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Metric.mem_closedBall, dist_zero_right, SetLike.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i j => ⟨h1, ?_⟩⟩
      have := (nullColMatrix_norm_entry_le (twistedCocycleElem H Un hU bt bpp σ - 1) i j).trans h2
      simpa using this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, nullColMatrix_norm_le_of_forall_le _ c hc (fun i j => ?_)⟩
      simpa using (h2 i j).2
  rw [e]
  refine hH'.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  have hcont : ContinuousOn (fun σ => (twistedCocycleElem H Un hU bt bpp σ).1 i j - infiniteIdentityMatrix i j)
      (H' : Set (baseGaloisGroup p)) :=
    ((twistedCocycleElem_cont hU hbpp hbt i j).mono hH'H).sub continuousOn_const
  exact hcont.preimage_isClosed_of_isClosed hH' Metric.isClosed_closedBall

end W

theorem dense_closed (hp3 : 3 ≤ p) {S : Set (baseGaloisGroup p)} (hS : IsClosed S)
    {H' : Subgroup (baseGaloisGroup p)} (hSH : S ⊆ H') (hmul : ∀ σ ∈ S, ∀ τ ∈ S, σ * τ ∈ S)
    (hker : ∀ σ ∈ H', inertiaCyclotomicChar p σ = 1 → σ ∈ S) {g : baseGaloisGroup p} (hg : g ∈ S)
    (hg1 : ‖((inertiaCyclotomicChar p g : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ)⁻¹) :
    ∀ σ ∈ H', ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ ‖((inertiaCyclotomicChar p g : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ →
      σ ∈ S := by
  intro σ hσ hσg
  have hp1 := p_one_lt p
  set χ' : baseGaloisGroup p → ℤ_[p] := fun σ => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) with hχ'
  have hχc : Continuous χ' := inertiaCyclotomicChar_cont (p := p)
  have hpow : ∀ x : ℕ, g ^ x ∈ S := by
    intro x
    induction x with
    | zero => rw [pow_zero]; exact hker 1 (one_mem _) (map_one _)
    | succ x ih => rw [pow_succ]; exact hmul _ ih _ hg
  have hd := fun L => AbsoluteGrothendieck.SenOperatorRankOne.A.natPowersApproximate_holds p hp3 (χ' g) (χ' σ) hg1 hσg L
  choose x hx using hd
  have hχpow : ∀ y : ℕ, χ' (g ^ y) = χ' g ^ y := fun y => by
    simp only [hχ', map_pow, Units.val_pow_eq_pow_val]
  have htend : Tendsto (fun L => χ' (g ^ x L)) atTop (𝓝 (χ' σ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun L : ℕ => ‖χ' g - 1‖ * ((p : ℝ) ^ L)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp1)).const_mul
        ‖χ' g - 1‖
      simpa using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) h0
    rw [hχpow, ← norm_neg, neg_sub]; exact hx L
  have hcpt : IsCompact S := hS.isCompact
  obtain ⟨τ, hτS, hcl⟩ := hcpt.exists_clusterPt (f := map (fun L => g ^ x L) atTop)
    (by rw [le_principal_iff, mem_map]; exact Eventually.of_forall (fun L => hpow _))
  have hcl2 : ClusterPt (χ' τ) (𝓝 (χ' σ)) :=
    hcl.map hχc.continuousAt (by rw [tendsto_map'_iff]; exact htend)
  have heq : χ' τ = χ' σ := eq_of_nhds_neBot hcl2
  have hker1 : inertiaCyclotomicChar p (σ * τ⁻¹) = 1 := by
    have hu : inertiaCyclotomicChar p τ = inertiaCyclotomicChar p σ := Units.ext heq
    rw [map_mul, map_inv, hu, mul_inv_cancel]
  have hστ : σ * τ⁻¹ ∈ S := hker _ (mul_mem hσ (inv_mem (hSH hτS))) hker1
  have := hmul _ hστ _ hτS
  simpa using this

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
