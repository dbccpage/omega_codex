import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.Instances.DiagonalAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SubstitutionNearIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.ActionCommutes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Properties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.Instances.PowerMapIsometry

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def coordinateCharacter (w : ℤ) (σ : padicInertiaSubgroup p) (i : Fin 2) : ℤ_[p] :=
  if i = 0 then inertiaCyclotomicCharVal p σ else ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p])

theorem coordinateCharacter_norm (w : ℤ) (σ : padicInertiaSubgroup p) (i : Fin 2) : ‖((coordinateCharacter p w σ i : ℤ_[p]) : ℚ_[p])‖ ≤ 1 :=
  PadicInt.norm_le_one _

theorem isDiagCyclotomicAction_apply_single {w : ℤ} {act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)}
    (hA : isDiagCyclotomicAction p w act) (σ : padicInertiaSubgroup p) (i j : Fin 2) :
    act σ (Pi.single i 1) j = if i = j then ((coordinateCharacter p w σ i : ℤ_[p]) : ℚ_[p]) else 0 := by
  rw [hA]
  fin_cases i <;> fin_cases j <;> simp [coordinateCharacter]

theorem actionMatrix_apply_of_isDiagCyclotomicAction {w : ℤ} {act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)}
    (hA : isDiagCyclotomicAction p w act) (σ : padicInertiaSubgroup p) (i j : Fin 2) :
    latticeActionMatrixEntry p act σ i j = if i = j then coordinateCharacter p w σ i else 0 := by
  have hv := isDiagCyclotomicAction_apply_single hA σ i j
  have hle : ‖act σ (Pi.single i 1) j‖ ≤ 1 := by
    rw [hv]; split_ifs
    · exact coordinateCharacter_norm w σ i
    · simp
  unfold latticeActionMatrixEntry
  refine (dif_pos hle).trans ?_
  apply PadicInt.ext
  show act σ (Pi.single i 1) j = _
  rw [hv]
  split_ifs <;> simp

theorem rankOneBaseCp_iota_injective₃ : Function.Injective (rankOneBaseCp p).ι := by
  intro a b hab
  have h : ‖(rankOneBaseCp p).ι (a - b)‖ = 0 := by rw [map_sub, hab, sub_self, norm_zero]
  rw [AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, norm_eq_zero, sub_eq_zero] at h
  exact h

theorem crossedHom_mul_of_coboundary {w : ℤ} (i : Fin 2) (H : Subgroup (padicInertiaSubgroup p)) (lam : ℂ_[p]) (e : padicInertiaSubgroup p → ℤ_[p])
    (he : ∀ σ ∈ H, (rankOneBaseCp p).ι (e σ) = (rankOneBaseCp p).ι (coordinateCharacter p w σ i) * (σ • lam) - lam)
    (σ : padicInertiaSubgroup p) (hσ : σ ∈ H) (τ : padicInertiaSubgroup p) (hτ : τ ∈ H) :
    e (σ * τ) = e σ + e τ * coordinateCharacter p w σ i := by
  apply rankOneBaseCp_iota_injective₃
  have hk : coordinateCharacter p w (σ * τ) i = coordinateCharacter p w σ i * coordinateCharacter p w τ i := by
    unfold coordinateCharacter
    split_ifs
    · simp [inertiaCyclotomicCharVal, map_mul]
    · rw [map_mul, mul_zpow, Units.val_mul]
  have hm : (σ * τ) • lam = σ • (τ • lam) := mul_smul σ τ lam
  have hfix : σ • ((rankOneBaseCp p).ι (coordinateCharacter p w τ i) * (τ • lam) - lam) =
      (rankOneBaseCp p).ι (coordinateCharacter p w τ i) * (σ • τ • lam) - σ • lam := by
    show galoisExtendCompletion (σ : padicAbsGaloisGroup p) ((rankOneBaseCp p).ι (coordinateCharacter p w τ i) * (τ • lam) - lam) =
      (rankOneBaseCp p).ι (coordinateCharacter p w τ i) * galoisExtendCompletion (σ : padicAbsGaloisGroup p) (τ • lam) - galoisExtendCompletion (σ : padicAbsGaloisGroup p) lam
    rw [map_sub, map_mul]
    congr 2
    exact AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_padicInt_coe σ _
  have h2 : (rankOneBaseCp p).ι (e τ) = (rankOneBaseCp p).ι (coordinateCharacter p w τ i) * (σ • τ • lam) - σ • lam := by
    rw [← AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_padicInt_coe σ (e τ), he τ hτ, hfix]
  rw [he _ (mul_mem hσ hτ), map_add, map_mul, he σ hσ, h2, hk, map_mul, hm]
  ring

theorem coboundary_exponent_map_one {w : ℤ} (i : Fin 2) (H : Subgroup (padicInertiaSubgroup p)) (lam : ℂ_[p]) (e : padicInertiaSubgroup p → ℤ_[p])
    (he : ∀ σ ∈ H, (rankOneBaseCp p).ι (e σ) = (rankOneBaseCp p).ι (coordinateCharacter p w σ i) * (σ • lam) - lam) : e 1 = 0 := by
  apply rankOneBaseCp_iota_injective₃
  have h1 : (1 : padicInertiaSubgroup p) • lam = lam := one_smul _ lam
  rw [he 1 (one_mem _), map_zero, h1]
  have : coordinateCharacter p w 1 i = 1 := by unfold coordinateCharacter; split_ifs <;> simp [inertiaCyclotomicCharVal]
  rw [this, map_one, one_mul, sub_self]

theorem galois_subst_binomialPower_coordinateCharacter {w : ℤ} {act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)}
    (hA : isDiagCyclotomicAction p w act) (σ : padicInertiaSubgroup p) (i : Fin 2) (b : ℤ_[p]) :
    latticeActionSubst p act σ (onePlusXPadicPow p i b) = onePlusXPadicPow p i (b * coordinateCharacter p w σ i) := by
  apply AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.mvPowerSeries_map_injective AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicIntToPadic_inj
  rw [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst_eq]
  unfold AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst
  rw [MvPowerSeries.map_subst (a := AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries p (latticeActionMatrixEntry p act) σ)
    (AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.sub_hs p (latticeActionMatrixEntry p act σ))]
  have hPz : (fun j => MvPowerSeries.map (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicIntToPadic p) (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries p (latticeActionMatrixEntry p act) σ j)) =
      AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicIntToPadic p) (latticeActionMatrixEntry p act σ) := by
    funext j
    simp only [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver, map_sub, map_prod, map_one,
      AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_padicBinomialPow_eq_subst]
    rfl
  rw [hPz, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_padicBinomialPow_eq_subst, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_padicBinomialPow_eq_subst]
  show subst _ (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.binomialPowerOver (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicIntToPadic p) i b) =
    AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.binomialPowerOver (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicIntToPadic p) i (b * coordinateCharacter p w σ i)
  refine (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.subst_binomialPowerOver_eq_prod _ (latticeActionMatrixEntry p act σ) i b).trans ?_
  rw [Fin.prod_univ_two, actionMatrix_apply_of_isDiagCyclotomicAction hA, actionMatrix_apply_of_isDiagCyclotomicAction hA]
  have h1 : ∀ j : Fin 2, (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.binomialPowerOver (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicIntToPadic p) j 0 :
      MvPowerSeries (Fin 2) ℚ_[p]) = 1 := by
    intro j
    rw [show AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.binomialPowerOver (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicIntToPadic p) j 0 =
      MvPowerSeries.map (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicIntToPadic p) (onePlusXPadicPow p j 0) from (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_padicBinomialPow_eq_subst _ j 0).symm,
      AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_zero_eq_one, map_one]
  fin_cases i <;> simp [h1]

theorem X_mem_padicMaximalIdeal {h : ℕ} (i : Fin h) : (X i : padicIntMvPowerSeries p h) ∈ padicSeriesMaximalIdeal p h :=
  Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem C_prime_mem_padicMaximalIdeal {h : ℕ} : (C (p : ℤ_[p]) : padicIntMvPowerSeries p h) ∈ padicSeriesMaximalIdeal p h :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem one_add_X_pow_sub_one_mem_pow_succ {h : ℕ} (i : Fin h) (K : ℕ) : ((1 + X i) ^ (p ^ K) - 1 : padicIntMvPowerSeries p h) ∈ padicSeriesMaximalIdeal p h ^ (K + 1) := by
  induction K with
  | zero => simpa using X_mem_padicMaximalIdeal (p := p) i
  | succ K ih =>
    set Q : padicIntMvPowerSeries p h := (1 + X i) ^ (p ^ K) - 1 with hQ
    have e : ((1 + X i) ^ (p ^ (K + 1)) - 1 : padicIntMvPowerSeries p h) = (1 + Q) ^ p - 1 := by
      rw [hQ, pow_succ, pow_mul]; ring
    have e2 : (1 + Q) ^ p - 1 =
        ∑ m ∈ Finset.range p, Q ^ (m + 1) * ((p.choose (m + 1) : ℕ) : padicIntMvPowerSeries p h) := by
      rw [add_comm, add_pow, Finset.sum_range_succ']
      simp
    rw [e, e2]
    refine Ideal.sum_mem _ fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hQm : Q ^ (m + 1) ∈ padicSeriesMaximalIdeal p h ^ (K + 1) := by
      rw [pow_succ]; exact Ideal.mul_mem_left _ _ ih
    rcases lt_or_ge (m + 1) p with hlt | hge
    · obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_self (by omega) hlt
      rw [hc, Nat.cast_mul, show ((p : ℕ) : padicIntMvPowerSeries p h) = C (p : ℤ_[p]) by simp, ← mul_assoc]
      refine Ideal.mul_mem_right _ _ ?_
      have := Ideal.mul_mem_mul hQm (C_prime_mem_padicMaximalIdeal (p := p))
      rwa [← pow_succ] at this
    · have hmp : m + 1 = p := by omega
      rw [hmp, Nat.choose_self, Nat.cast_one, mul_one]
      have := Ideal.pow_mem_pow ih p
      rw [← pow_mul] at this
      exact Ideal.pow_le_pow_right (by nlinarith) this

theorem binomialPower_sub_one_mem_pow_succ {h : ℕ} (i : Fin h) (K : ℕ) (b : ℤ_[p]) :
    onePlusXPadicPow p i ((p : ℤ_[p]) ^ K * b) - 1 ∈ padicSeriesMaximalIdeal p h ^ (K + 1) := by
  have hQ0 : constantCoeff ((1 + X i) ^ (p ^ K) - 1 : padicIntMvPowerSeries p h) = 0 := by simp
  have hs : HasSubst (fun _ : Fin 1 => ((1 + X i) ^ (p ^ K) - 1 : padicIntMvPowerSeries p h)) :=
    hasSubst_of_constantCoeff_zero fun _ => hQ0
  obtain ⟨G, hG⟩ : (X 0 : MvPowerSeries (Fin 1) ℤ_[p]) ∣ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.padicBinomialSeries₂ (RingHom.id ℤ_[p]) b - 1 := by
    rw [MvPowerSeries.X_dvd_iff]
    intro m hm
    have hm0 : m = 0 := Finsupp.ext fun j => by fin_cases j; exact hm
    rw [hm0, coeff_zero_eq_constantCoeff_apply, map_sub, map_one, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.constantCoeff_padicBinomialSeries, sub_self]
  have e1 : subst (fun _ : Fin 1 => ((1 + X i) ^ (p ^ K) - 1 : padicIntMvPowerSeries p h)) (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.padicBinomialSeries₂ (RingHom.id ℤ_[p]) b) - 1 =
      subst (fun _ : Fin 1 => ((1 + X i) ^ (p ^ K) - 1 : padicIntMvPowerSeries p h)) (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.padicBinomialSeries₂ (RingHom.id ℤ_[p]) b - 1) := by
    rw [subst_sub hs, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.mvPowerSeries_subst_one hs]
  rw [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_p_pow_mul, e1, hG, subst_mul hs, subst_X hs]
  exact Ideal.mul_mem_right _ _ (one_add_X_pow_sub_one_mem_pow_succ i K)

theorem coordinateCharacter_cont (w : ℤ) (i : Fin 2) : Continuous (fun σ : padicInertiaSubgroup p => coordinateCharacter p w σ i) := by
  unfold coordinateCharacter
  split_ifs
  · exact inertiaCyclotomicChar_cont
  · rcases Int.eq_nat_or_neg w with ⟨k, hk | hk⟩
    · subst hk
      have e : (fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ ^ (k : ℤ) : ℤ_[p]ˣ) : ℤ_[p])) =
          fun σ => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) ^ k := by
        funext σ; rw [zpow_natCast, Units.val_pow_eq_pow_val]
      rw [e]; exact inertiaCyclotomicChar_cont.pow k
    · subst hk
      have e : (fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ ^ (-(k : ℤ)) : ℤ_[p]ˣ) : ℤ_[p])) =
          fun σ => ((inertiaCyclotomicChar p σ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ k := by
        funext σ; rw [zpow_neg, zpow_natCast, map_inv, ← inv_pow, Units.val_pow_eq_pow_val]
      rw [e]; exact (inertiaCyclotomicChar_cont.comp continuous_inv).pow k

theorem eventually_prime_pow_dvd_coboundary_exponent {w : ℤ} (i : Fin 2) (H : Subgroup (padicInertiaSubgroup p)) (lam : ℂ_[p]) (e : padicInertiaSubgroup p → ℤ_[p])
    (he : ∀ σ ∈ H, (rankOneBaseCp p).ι (e σ) = (rankOneBaseCp p).ι (coordinateCharacter p w σ i) * (σ • lam) - lam) (k : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H → (p : ℤ_[p]) ^ k ∣ e σ := by
  set g : padicInertiaSubgroup p → ℂ_[p] := fun σ => (rankOneBaseCp p).ι (coordinateCharacter p w σ i) * (σ • lam) - lam with hg
  have hgc : Continuous g :=
    (((rankOneBaseCp p).ι_cont.comp (coordinateCharacter_cont w i)).mul ((rankOneBaseCp p).orbit_cont lam)).sub continuous_const
  have hg1 : g 1 = 0 := by
    have h1 : (1 : padicInertiaSubgroup p) • lam = lam := one_smul _ lam
    have hk1 : coordinateCharacter p w 1 i = 1 := by unfold coordinateCharacter; split_ifs <;> simp [inertiaCyclotomicCharVal]
    simp only [hg, h1, hk1, map_one, one_mul, sub_self]
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hev : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ‖g σ‖ < (p : ℝ) ^ (-(k : ℤ)) := by
    have := (hgc.tendsto 1) (Metric.ball_mem_nhds (g 1) hpos)
    filter_upwards [this] with σ hσ
    rw [Set.mem_preimage, Metric.mem_ball, hg1, dist_zero_right] at hσ
    exact hσ
  filter_upwards [hev] with σ hσ hH
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe,
    he σ hH]
  exact hσ.le

theorem one_add_X_mul_pderiv_binomialPower (i j : Fin 2) (a : ℤ_[p]) :
    (1 + X j) * pderiv (R := ℂ_[p]) j (MvPowerSeries.map (rankOneBaseCp p).ι (onePlusXPadicPow p i a)) =
      if j = i then C ((rankOneBaseCp p).ι a) * MvPowerSeries.map (rankOneBaseCp p).ι (onePlusXPadicPow p i a) else 0 := by
  have hs := AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.hasSubst_const_X (K := ℂ_[p]) (h := 2) i
  rw [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_padicBinomialPow_eq_subst, AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.pderiv_subst_mvPowerSeries_chain_rule hs, Fin.sum_univ_one]
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl, pderiv_X_self, mul_one]
    have h1 : (1 + X j : MvPowerSeries (Fin 2) ℂ_[p]) =
        subst (fun _ : Fin 1 => (X j : MvPowerSeries (Fin 2) ℂ_[p])) (1 + X 0 : MvPowerSeries (Fin 1) ℂ_[p]) := by
      rw [subst_add hs, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.mvPowerSeries_subst_one hs, subst_X hs]
    rw [h1, ← subst_mul hs, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.one_add_X_mul_pderiv_padicBinomialSeries, subst_mul hs, subst_C]
  · rw [if_neg hji, pderiv_X_of_ne (Ne.symm hji), mul_zero, mul_zero]

theorem actA_Clog {w : ℤ} {act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)}
    (hA : isDiagCyclotomicAction p w act) (σ : padicInertiaSubgroup p) (i : Fin 2) (c : ℂ_[p]) :
    inertiaPowerSeriesAction p act σ (C c * logOneAddX₂ p i) =
      C (σ • c) * (C ((rankOneBaseCp p).ι (coordinateCharacter p w σ i)) * logOneAddX₂ p i) := by
  rw [← AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.powerSeriesActionHom_apply, map_mul, AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.powerSeriesActionHom_apply,
    AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.powerSeriesActionHom_apply, AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.inertia_act_C, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.action_log_one_add_X,
    Fin.sum_univ_two, actionMatrix_apply_of_isDiagCyclotomicAction hA, actionMatrix_apply_of_isDiagCyclotomicAction hA]
  fin_cases i <;> simp

theorem norm_nat_inv (k : ℕ) (hk : k ≠ 0) : ‖(k : ℂ_[p])‖⁻¹ ≤ k := by
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).one_lt.ne'
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p hp1
  have hnat : ‖((p ^ e * m : ℕ) : ℂ_[p])‖ = ‖((p ^ e * m : ℕ) : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  have hm1 : ‖(m : ℚ_[p])‖ = 1 := by
    refine le_antisymm ?_ ?_
    · simpa using Padic.norm_int_le_one (p := p) (m : ℤ)
    · by_contra hlt
      push Not at hlt
      exact hm (Padic.norm_natCast_lt_one_iff.1 hlt)
  rw [hnat, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, hm1, mul_one, inv_pow, inv_inv]
  have hm0 : 1 ≤ m := Nat.pos_of_ne_zero (fun h => hm (h ▸ dvd_zero p))
  calc (p : ℝ) ^ e = ((p ^ e : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((p ^ e * m : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right _ hm0

theorem coordinateCharacter_rN (hp3 : 3 ≤ p) (N : ℝ) (hN0 : 0 < N) (k : ℕ) :
    (k : ℝ) * ((p : ℝ) ^ (-(1 : ℝ) / N)) ^ k ≤ N := by
  have hp : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0 : ℝ) < p := by linarith
  set L := Real.log p with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hp0]
    have := Real.exp_one_lt_d9
    linarith
  have hρ : ((p : ℝ) ^ (-(1 : ℝ) / N)) ^ k = Real.exp (-((k : ℝ) / N * L)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, Real.rpow_def_of_pos hp0]
    congr 1
    ring
  set y : ℝ := (k : ℝ) / N * L with hy
  have hy0 : 0 ≤ y := by positivity
  have hk : (k : ℝ) = N * y / L := by
    rw [hy]; field_simp
  have hyexp : y * Real.exp (-y) ≤ 1 := by
    have h1 := Real.add_one_le_exp y
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos y)]
    linarith
  calc (k : ℝ) * ((p : ℝ) ^ (-(1 : ℝ) / N)) ^ k = N * (y * Real.exp (-y)) / L := by rw [hρ, hk]; ring
    _ ≤ N * 1 / 1 := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hyexp hN0.le) one_pos hL1
    _ = N := by ring

theorem coordinateCharacter_rho (hp3 : 3 ≤ p) (n k : ℕ) : (k : ℝ) * torsionPointRadius p n ^ k ≤ (p : ℝ) ^ (n + 2) := by
  have hp : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hN0 : 0 < (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  refine (coordinateCharacter_rN hp3 _ hN0 k).trans ?_
  rw [pow_succ (p : ℝ) (n + 1)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem log_gauss (hp3 : 3 ≤ p) (i : Fin 2) (n : ℕ) :
    polyradiusGaussNorm (fun _ : Fin 2 => torsionPointRadius p n) (logOneAddX₂ p i) ≤ (p : ℝ) ^ (n + 2) := by
  have hρ0 := (zero_lt_levelRadius (p := p) n).le
  refine polyradiusGaussNorm_le_of_forall_le (by positivity) fun t => ?_
  show ‖logOneAddX₂ p i t‖ * t.prod (fun j e => (fun _ : Fin 2 => torsionPointRadius p n) j ^ e) ≤ _
  unfold logOneAddX₂
  split_ifs with ht
  · obtain ⟨h1, h2⟩ := ht
    have hprod : t.prod (fun j e => (fun _ : Fin 2 => torsionPointRadius p n) j ^ e) = torsionPointRadius p n ^ (t i) := by
      conv_lhs => rw [h1]
      rw [Finsupp.prod_single_index (h := fun j e => (fun _ : Fin 2 => torsionPointRadius p n) j ^ e) (pow_zero _)]
    rw [hprod, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
    exact (mul_le_mul_of_nonneg_right (norm_nat_inv (t i) h2.ne') (pow_nonneg hρ0 _)).trans
      (coordinateCharacter_rho hp3 n (t i))
  · rw [norm_zero, zero_mul]; positivity

theorem E_map_binomialPower_eq_log_mul (w : ℤ) (i : Fin 2) (a : ℤ_[p]) :
    twistEuler p w (MvPowerSeries.map (rankOneBaseCp p).ι (onePlusXPadicPow p i a)) =
      C (if i = 0 then (1 : ℂ_[p]) else (w : ℂ_[p])) * logOneAddX₂ p i *
        (C ((rankOneBaseCp p).ι a) * MvPowerSeries.map (rankOneBaseCp p).ι (onePlusXPadicPow p i a)) := by
  unfold twistEuler
  rw [mul_assoc (logOneAddX₂ p 0), mul_assoc (C (w : ℂ_[p]) * logOneAddX₂ p 1), one_add_X_mul_pderiv_binomialPower, one_add_X_mul_pderiv_binomialPower]
  fin_cases i <;> simp

theorem coboundary_binomial_log_data (hp3 : 3 ≤ p) (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2))
    (hA : isDiagCyclotomicAction p w act) (H : Subgroup (padicInertiaSubgroup p)) (lam : ℂ_[p]) (e : padicInertiaSubgroup p → ℤ_[p])
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (i : Fin 2)
    (he : ∀ σ ∈ H, (rankOneBaseCp p).ι (e σ) = (rankOneBaseCp p).ι (coordinateCharacter p w σ i) * (σ • lam) - lam) :
    ∃ (n1 : ℕ) (c : ℝ), isTwistSenData p w act H
      (fun σ => (Matrix.of fun _ _ => onePlusXPadicPow p i (e σ) : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p 2)))
      (Matrix.of fun _ _ => C ((if i = 0 then (1 : ℂ_[p]) else (w : ℂ_[p])) * lam) * logOneAddX₂ p i :
        Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) n1 c := by
  set cw : ℂ_[p] := if i = 0 then (1 : ℂ_[p]) else (w : ℂ_[p]) with hcw
  have hcw1 : ‖cw‖ ≤ 1 := by
    rw [hcw]; split_ifs
    · simp
    · exact IsUltrametricDist.norm_intCast_le_one ℂ_[p] w
  have hcws : ∀ σ : padicInertiaSubgroup p, σ • (cw * lam) = cw * (σ • lam) := by
    intro σ
    show galoisExtendCompletion (σ : padicAbsGaloisGroup p) (cw * lam) = cw * galoisExtendCompletion (σ : padicAbsGaloisGroup p) lam
    rw [map_mul, hcw]
    split_ifs
    · rw [map_one]
    · rw [map_intCast]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ‖lam‖ < (p : ℝ) ^ K :=
    pow_unbounded_of_one_lt _ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  refine ⟨0, 2 + K, hH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext a b
    fin_cases a; fin_cases b
    simp [coboundary_exponent_map_one i H lam e he, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_zero_eq_one]
  · intro σ hσ τ hτ
    ext a b
    fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    rw [crossedHom_mul_of_coboundary i H lam e he σ hσ τ hτ, galois_subst_binomialPower_coordinateCharacter hA, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_add_eq_mul]
  · intro k
    filter_upwards [eventually_prime_pow_dvd_coboundary_exponent i H lam e he k] with σ hσ hH' a b
    obtain ⟨b', hb'⟩ := hσ hH'
    fin_cases a; fin_cases b
    simp only [Matrix.of_apply, Matrix.one_apply_eq]
    rw [hb']
    exact Ideal.pow_le_pow_right (Nat.le_succ k) (binomialPower_sub_one_mem_pow_succ i k b')
  · intro r hr a b
    obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
    exact mul_mem (MvPowerSeries.isRestricted_C _ _) (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.log_one_add_X_mem_tateAlgebra i hr0.le hr1)
  · intro n _ a b
    have hv : (![torsionPointRadius p n, torsionPointRadius p n] : Fin 2 → ℝ) = fun _ => torsionPointRadius p n := by
      funext j; fin_cases j <;> rfl
    have hrh : ∀ j : Fin 2, 0 < (fun _ : Fin 2 => torsionPointRadius p n) j := fun _ => zero_lt_levelRadius n
    show polyradiusGaussNorm ![torsionPointRadius p n, torsionPointRadius p n] (C (cw * lam) * logOneAddX₂ p i) ≤ _
    rw [hv, polyradiusGaussNorm_mul hrh (MvPowerSeries.isRestricted_C _ _)
      (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.log_one_add_X_mem_tateAlgebra i (zero_lt_levelRadius n).le (one_gt_levelRadius n)), polyradiusGaussNorm_C, norm_mul]
    have hlog := log_gauss hp3 i n
    have h0 := polyradiusGaussNorm_nonneg (fun _ : Fin 2 => torsionPointRadius p n) (logOneAddX₂ p i)
    have hpow : (p : ℝ) ^ ((n : ℝ) + (2 + (K : ℝ))) = (p : ℝ) ^ K * (p : ℝ) ^ (n + 2) := by
      rw [show (n : ℝ) + (2 + (K : ℝ)) = ((K + (n + 2) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_add]
    rw [hpow]
    calc ‖cw‖ * ‖lam‖ * polyradiusGaussNorm (fun _ : Fin 2 => torsionPointRadius p n) (logOneAddX₂ p i)
        ≤ 1 * (p : ℝ) ^ K * (p : ℝ) ^ (n + 2) :=
          mul_le_mul (mul_le_mul hcw1 hK.le (norm_nonneg _) zero_le_one) hlog h0 (by positivity)
      _ = (p : ℝ) ^ K * (p : ℝ) ^ (n + 2) := by ring
  · intro σ hσ
    refine Matrix.ext fun a b => ?_
    fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, cocycleOverPadicComplex]
    rw [actA_Clog hA, E_map_binomialPower_eq_log_mul, ← hcw, hcws, he σ hσ]
    simp only [map_sub, map_mul]
    ring

theorem coboundary_data_x : coboundaryDataX := by
  intro p _ hp3 w act hA H lam e hH he
  obtain ⟨n1, c, hD⟩ := coboundary_binomial_log_data hp3 w act hA H lam e hH 0 (fun σ hσ => by
    rw [he σ hσ]; simp [coordinateCharacter])
  have hT : (Matrix.of fun _ _ => C ((if (0 : Fin 2) = 0 then (1 : ℂ_[p]) else (w : ℂ_[p])) * lam) *
      logOneAddX₂ p 0 : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) = Matrix.of fun _ _ => C lam * logOneAddX₂ p 0 := by
    simp
  rw [hT] at hD
  exact ⟨n1, c, hD⟩

theorem coboundary_data_y : coboundaryDataY := by
  intro p _ hp3 w act hA H lam y hH hy
  obtain ⟨n1, c, hD⟩ := coboundary_binomial_log_data hp3 w act hA H lam y hH 1 (fun σ hσ => by
    rw [hy σ hσ]; simp [coordinateCharacter])
  have hT : (Matrix.of fun _ _ => C ((if (1 : Fin 2) = 0 then (1 : ℂ_[p]) else (w : ℂ_[p])) * lam) *
      logOneAddX₂ p 1 : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) =
      Matrix.of fun _ _ => C ((w : ℂ_[p]) * lam) * logOneAddX₂ p 1 := by
    simp
  rw [hT] at hD
  exact ⟨n1, c, hD⟩

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
