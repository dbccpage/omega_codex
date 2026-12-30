import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Examples.Cocycles
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Defs

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbIn

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem coeff_X_mul_eq_ite_single_le₂ {h : ℕ} (i : Fin h) (g : padicIntMvPowerSeries p h) (I : Fin h →₀ ℕ) :
    coeff I (X i * g) = if Finsupp.single i 1 ≤ I then coeff (I - Finsupp.single i 1) g else 0 := by
  rw [show (X i : padicIntMvPowerSeries p h) = monomial (Finsupp.single i 1) 1 from rfl, coeff_monomial_mul, one_mul]

theorem mem_maximalIdeal_pow_of_coeff_eq_zero {h : ℕ} (k : ℕ) :
    ∀ f : padicIntMvPowerSeries p h, (∀ L : Fin h →₀ ℕ, L.degree < k → coeff L f = 0) → f ∈ padicSeriesMaximalIdeal p h ^ k := by
  classical
  induction k with
  | zero => intro f _; simp
  | succ k ih =>
    intro f hf
    let g : Fin h → padicIntMvPowerSeries p h := fun i L =>
      if ∀ j, j < i → L j = 0 then coeff (L + Finsupp.single i 1) f else 0
    have hg : ∀ i, g i ∈ padicSeriesMaximalIdeal p h ^ k := fun i => ih _ fun L hL => by
      show (if ∀ j, j < i → L j = 0 then coeff (L + Finsupp.single i 1) f else 0) = 0
      split_ifs
      · exact hf _ (by rw [map_add, Finsupp.degree_single]; omega)
      · rfl
    have he : f = ∑ i, X i * g i := by
      ext I
      rw [map_sum]
      simp only [coeff_X_mul_eq_ite_single_le₂]
      by_cases hI : I = 0
      · subst hI
        rw [hf 0 (by simp)]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        rw [if_neg]
        intro hle
        have := hle i
        simp at this
      · have hne : I.support.Nonempty := Finsupp.support_nonempty_iff.2 hI
        set i0 := I.support.min' hne with hi0
        have hi0m : i0 ∈ I.support := Finset.min'_mem _ _
        have hmin : ∀ j, j < i0 → I j = 0 := fun j hj => by
          by_contra hc
          have := Finset.min'_le I.support j (Finsupp.mem_support_iff.2 hc)
          exact absurd hj (not_lt.2 this)
        have hle0 : Finsupp.single i0 1 ≤ I := by
          rw [Finsupp.single_le_iff]
          have := Finsupp.mem_support_iff.1 hi0m
          omega
        rw [Finset.sum_eq_single i0]
        · rw [if_pos hle0]
          have hc : ∀ j, j < i0 → (I - Finsupp.single i0 1 : Fin h →₀ ℕ) j = 0 := fun j hj => by
            rw [Finsupp.tsub_apply, hmin j hj, zero_tsub]
          show coeff I f = (if ∀ j, j < i0 → (I - Finsupp.single i0 1 : Fin h →₀ ℕ) j = 0 then
            coeff (I - Finsupp.single i0 1 + Finsupp.single i0 1) f else 0)
          rw [if_pos hc, tsub_add_cancel_of_le hle0]
        · intro i _ hi
          split_ifs with hle
          · show (if ∀ j, j < i → (I - Finsupp.single i 1 : Fin h →₀ ℕ) j = 0 then
              coeff (I - Finsupp.single i 1 + Finsupp.single i 1) f else 0) = 0
            rw [if_neg]
            intro hall
            have hIi : I i ≠ 0 := by
              have := (Finsupp.single_le_iff).1 hle
              omega
            have hlt : i0 < i := lt_of_le_of_ne
              (Finset.min'_le I.support i (Finsupp.mem_support_iff.2 hIi)) (Ne.symm hi)
            have := hall i0 hlt
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_lt hlt), tsub_zero] at this
            exact Finsupp.mem_support_iff.1 hi0m this
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [he, pow_succ']
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (AbsoluteGrothendieck.AbelRelationTateTwists.U.X_mem_padicMaximalIdeal (p := p) i) (hg i)

def fixedModIdealSubring {h : ℕ} (Φ : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h) (J : Ideal (padicIntMvPowerSeries p h)) :
    Subring (padicIntMvPowerSeries p h) where
  carrier := {f | Φ f - f ∈ J}
  mul_mem' := fun {a b} ha hb => by
    show Φ (a * b) - a * b ∈ J
    have e : Φ (a * b) - a * b = Φ a * (Φ b - b) + (Φ a - a) * b := by rw [map_mul]; ring
    rw [e]
    exact J.add_mem (J.mul_mem_left _ hb) (J.mul_mem_right _ ha)
  one_mem' := by
    show Φ 1 - 1 ∈ J
    rw [map_one, sub_self]; exact J.zero_mem
  add_mem' := fun {a b} ha hb => by
    show Φ (a + b) - (a + b) ∈ J
    have e : Φ (a + b) - (a + b) = (Φ a - a) + (Φ b - b) := by rw [map_add]; ring
    rw [e]; exact J.add_mem ha hb
  zero_mem' := by
    show Φ 0 - 0 ∈ J
    rw [map_zero, sub_self]; exact J.zero_mem
  neg_mem' := fun {a} ha => by
    show Φ (-a) - -a ∈ J
    have e : Φ (-a) - -a = -(Φ a - a) := by rw [map_neg]; ring
    rw [e]; exact J.neg_mem ha

theorem monomial_mem_of_C_mem_of_X_mem {h : ℕ} (S : Subring (padicIntMvPowerSeries p h)) (hC : ∀ c, (C c : padicIntMvPowerSeries p h) ∈ S)
    (hX : ∀ i, (X i : padicIntMvPowerSeries p h) ∈ S) (I : Fin h →₀ ℕ) (c : ℤ_[p]) :
    (monomial I c : padicIntMvPowerSeries p h) ∈ S := by
  classical
  have h1 : ∀ I : Fin h →₀ ℕ, (monomial I (1 : ℤ_[p]) : padicIntMvPowerSeries p h) ∈ S := by
    intro I
    induction I using Finsupp.induction with
    | zero => exact S.one_mem
    | single_add i n J _ _ ih =>
      rw [show (monomial (Finsupp.single i n + J) (1 : ℤ_[p]) : padicIntMvPowerSeries p h) =
          monomial (Finsupp.single i n) 1 * monomial J 1 by rw [monomial_mul_monomial, one_mul],
        ← X_pow_eq]
      exact S.mul_mem (S.pow_mem (hX i) n) ih
  rw [show (monomial I c : padicIntMvPowerSeries p h) = C c * monomial I 1 by
    rw [← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]]
  exact S.mul_mem (hC c) (h1 I)

theorem map_sub_self_mem_maximalIdeal_pow {h : ℕ} (Φ : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h) (k : ℕ)
    (hC : ∀ c, Φ (C c) = C c) (hmm : ∀ i, Φ (X i) ∈ padicSeriesMaximalIdeal p h)
    (hX : ∀ i, Φ (X i) - X i ∈ padicSeriesMaximalIdeal p h ^ k) (f : padicIntMvPowerSeries p h) :
    Φ f - f ∈ padicSeriesMaximalIdeal p h ^ k := by
  classical
  set S := fixedModIdealSubring Φ (padicSeriesMaximalIdeal p h ^ k)
  set T : padicIntMvPowerSeries p h := ∑ I ∈ AbsoluteGrothendieck.MultivariableSenOperator.J.multiIndicesDegreeLe h k, monomial I (coeff I f) with hT
  have hTS : T ∈ S := S.sum_mem fun I _ => monomial_mem_of_C_mem_of_X_mem S
    (fun c => show Φ (C c) - C c ∈ _ by rw [hC, sub_self]; exact Ideal.zero_mem _) hX I _
  have hR : f - T ∈ padicSeriesMaximalIdeal p h ^ k := by
    refine mem_maximalIdeal_pow_of_coeff_eq_zero k _ fun L hL => ?_
    have hLb : L ∈ AbsoluteGrothendieck.MultivariableSenOperator.J.multiIndicesDegreeLe h k := by
      rw [AbsoluteGrothendieck.MultivariableSenOperator.J.mem_multiIndicesDegreeLe_iff]
      have : multiIndexTotalDegree L = L.degree := by
        simp [multiIndexTotalDegree, Finsupp.sum]
        rfl
      omega
    rw [map_sub, hT, map_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq (AbsoluteGrothendieck.MultivariableSenOperator.J.multiIndicesDegreeLe h k) L, if_pos hLb, sub_self]
  have hmmk : ∀ g ∈ padicSeriesMaximalIdeal p h ^ k, Φ g ∈ padicSeriesMaximalIdeal p h ^ k := by
    have h1 : padicSeriesMaximalIdeal p h ≤ (padicSeriesMaximalIdeal p h).comap Φ := by
      unfold padicSeriesMaximalIdeal
      rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | ⟨i, rfl⟩
      · rw [SetLike.mem_coe, Ideal.mem_comap, hC]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · exact hmm i
    have h2 : padicSeriesMaximalIdeal p h ^ k ≤ (padicSeriesMaximalIdeal p h ^ k).comap Φ :=
      (Ideal.pow_right_mono h1 k).trans (Ideal.le_comap_pow _ k)
    exact fun g hg => h2 hg
  have e : Φ f - f = (Φ T - T) + (Φ (f - T) - (f - T)) := by rw [map_sub]; ring
  rw [e]
  exact Ideal.add_mem _ hTS (Ideal.sub_mem _ (hmmk _ hR) hR)

theorem tateTwistSubst_X (σ : padicInertiaSubgroup p) (i : Fin (1 + 1 + 0)) :
    latticeActionSubst p (cyclotomicTwistAction₂ p) σ (X i) = onePlusXPadicPow p i (inertiaCyclotomicCharVal p σ) - 1 := by
  have h1 := galois_subst_binomialPower_eq_mul_chi σ i 1
  rw [one_mul, AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_one] at h1
  have hadd : latticeActionSubst p (cyclotomicTwistAction₂ p) σ (1 + X i) = 1 + latticeActionSubst p (cyclotomicTwistAction₂ p) σ (X i) := by
    rw [tateTwistSubst_eq_galoisSubst, tateTwistSubst_eq_galoisSubst, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst_ringHom, map_add, map_one]
  rw [hadd] at h1
  rw [← h1]
  ring

theorem tateTwistSubst_one_apply (f : padicIntMvPowerSeries p (1 + 1 + 0)) : latticeActionSubst p (cyclotomicTwistAction₂ p) 1 f = f := by
  have hP : AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries p tateTwistMatrix 1 = X := funext fun i => by
    have e := tateTwistSubst_X (p := p) 1 i
    rw [tateTwistSubst_eq_galoisSubst] at e
    unfold AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst at e
    rw [subst_X (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries_hasSubst _ _)] at e
    rw [e, cyclotomicChar_inertia_one, AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_one]
    ring
  rw [tateTwistSubst_eq_galoisSubst]
  unfold AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst
  rw [hP, subst_self]
  rfl

theorem tateTwistSubst_sub_mem_maximalIdeal_pow (k : ℕ) (σ : padicInertiaSubgroup p) (hσ : (p : ℤ_[p]) ^ k ∣ inertiaCyclotomicCharVal p σ - 1)
    (f : padicIntMvPowerSeries p (1 + 1 + 0)) : latticeActionSubst p (cyclotomicTwistAction₂ p) σ f - f ∈ padicSeriesMaximalIdeal p (1 + 1 + 0) ^ k := by
  set Φ : padicIntMvPowerSeries p (1 + 1 + 0) →+* padicIntMvPowerSeries p (1 + 1 + 0) :=
    (substAlgHom (R := ℤ_[p]) (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries_hasSubst tateTwistMatrix σ)).toRingHom with hΦd
  have hΦ : ∀ g, Φ g = latticeActionSubst p (cyclotomicTwistAction₂ p) σ g := fun g => by
    rw [tateTwistSubst_eq_galoisSubst, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst_ringHom]
    rfl
  have key := map_sub_self_mem_maximalIdeal_pow Φ k (fun c => by rw [hΦ, actionSubst_C])
    (fun i => by
      rw [hΦ, tateTwistSubst_X]
      have := AbsoluteGrothendieck.AbelRelationTateTwists.U.binomialPower_sub_one_mem_pow_succ (p := p) i 0 (inertiaCyclotomicCharVal p σ)
      rwa [pow_zero, one_mul, zero_add, pow_one] at this)
    (fun i => by
      rw [hΦ, tateTwistSubst_X]
      have e : onePlusXPadicPow p i (inertiaCyclotomicCharVal p σ) - 1 - X i =
          (1 + X i) * (onePlusXPadicPow p i (inertiaCyclotomicCharVal p σ - 1) - 1) := by
        rw [← AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_one, mul_sub, ← AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_add, add_sub_cancel,
          AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_one]
        ring
      rw [e]
      exact Ideal.mul_mem_left _ _ (binomialPower_sub_one_mem_pow_of_dvd i k hσ)) f
  rwa [hΦ] at key

theorem isRankOneCocycle_unitCoboundaryCocycle (u : (padicIntMvPowerSeries p (1 + 1 + 0))ˣ) :
    isRankOneCocycle p (cyclotomicTwistAction₂ p) ⊤ (unitCoboundaryCocycle p (cyclotomicTwistAction₂ p) u) := by
  refine ⟨isOpen_univ, ?_, fun σ _ τ _ => ?_, fun k => ?_⟩
  · unfold unitCoboundaryCocycle
    rw [tateTwistSubst_one_apply]
    exact u.mul_inv
  · unfold unitCoboundaryCocycle
    rw [tateTwistSubst_mul_apply, tateTwistSubst_map_mul]
    have hinv : latticeActionSubst p (cyclotomicTwistAction₂ p) σ (u : padicIntMvPowerSeries p (1 + 1 + 0)) *
        latticeActionSubst p (cyclotomicTwistAction₂ p) σ ((u⁻¹ : (padicIntMvPowerSeries p (1 + 1 + 0))ˣ) : padicIntMvPowerSeries p (1 + 1 + 0)) = 1 := by
      rw [← tateTwistSubst_map_mul, u.mul_inv, tateTwistSubst_map_one]
    linear_combination (-(latticeActionSubst p (cyclotomicTwistAction₂ p) σ (latticeActionSubst p (cyclotomicTwistAction₂ p) τ (u : padicIntMvPowerSeries p (1 + 1 + 0))) *
      ((u⁻¹ : (padicIntMvPowerSeries p (1 + 1 + 0))ˣ) : padicIntMvPowerSeries p (1 + 1 + 0)))) * hinv
  · have hc : Continuous fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1 :=
      (inertiaCyclotomicChar_cont (p := p)).sub continuous_const
    filter_upwards [eventually_pow_dvd_nhds_one hc (by simp) k] with σ hσ _
    unfold unitCoboundaryCocycle
    have e : latticeActionSubst p (cyclotomicTwistAction₂ p) σ (u : padicIntMvPowerSeries p (1 + 1 + 0)) *
        ((u⁻¹ : (padicIntMvPowerSeries p (1 + 1 + 0))ˣ) : padicIntMvPowerSeries p (1 + 1 + 0)) - 1 =
        (latticeActionSubst p (cyclotomicTwistAction₂ p) σ (u : padicIntMvPowerSeries p (1 + 1 + 0)) - u) *
          ((u⁻¹ : (padicIntMvPowerSeries p (1 + 1 + 0))ˣ) : padicIntMvPowerSeries p (1 + 1 + 0)) := by
      rw [sub_mul, u.mul_inv]
    rw [e]
    exact Ideal.mul_mem_right _ _ (tateTwistSubst_sub_mem_maximalIdeal_pow k σ hσ _)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbIn
