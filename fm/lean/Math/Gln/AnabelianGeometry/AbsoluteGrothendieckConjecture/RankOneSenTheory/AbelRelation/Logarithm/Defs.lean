import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Logarithm.DerivativeIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SubstitutionNearIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ}


theorem scaledLogCoeff_def (j : Fin h) :
    (onePlusXPadicPow p j (p : ℤ_[p]) - 1 : padicIntMvPowerSeries p h) = (1 + X j) ^ p - 1 := by
  rw [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_natCast]

theorem hasSubst_one_add_X_pow_sub_one₃ : HasSubst (fun i : Fin h => (onePlusXPadicPow p i (p : ℤ_[p]) - 1 : padicIntMvPowerSeries p h)) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [scaledLogCoeff_def]; simp

theorem one_add_X_pow_char_zmod (i : Fin h) :
    ((1 + X i) ^ p : MvPowerSeries (Fin h) (ZMod p)) = 1 + X i ^ p := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := map_frobenius_expand (R := ZMod p) (σ := Fin h) p hp0 (f := 1 + X i)
  rw [← this, ZMod.frobenius_zmod, map_add, expand_X, map_one]
  simp

theorem pow_sub_seriesFrobenius_dvd (c : padicIntMvPowerSeries p h) :
    ∃ w : padicIntMvPowerSeries p h, c ^ p - seriesFrobenius p c = C (p : ℤ_[p]) * w := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set π : ℤ_[p] →+* ZMod p := PadicInt.toZMod with hπ
  have hmap : MvPowerSeries.map π (c ^ p - seriesFrobenius p c) = 0 := by
    rw [map_sub, map_pow, seriesFrobenius, map_subst hasSubst_one_add_X_pow_sub_one₃]
    have ha : (fun i : Fin h => MvPowerSeries.map π (onePlusXPadicPow p i (p : ℤ_[p]) - 1 : padicIntMvPowerSeries p h)) =
        fun i => (X i : MvPowerSeries (Fin h) (ZMod p)) ^ p := by
      funext i
      rw [scaledLogCoeff_def, map_sub, map_pow, map_add, map_one, map_X, one_add_X_pow_char_zmod]
      ring
    rw [ha]
    have he : subst (fun i : Fin h => (X i : MvPowerSeries (Fin h) (ZMod p)) ^ p)
        (MvPowerSeries.map π c) = expand p hp0 (MvPowerSeries.map π c) := by
      rw [expand, coe_substAlgHom]
    rw [he, ← map_frobenius_expand (R := ZMod p) p hp0, ZMod.frobenius_zmod, MvPowerSeries.map_id,
      RingHom.id_apply, sub_self]
  have hdiv : ∀ I, ∃ w : ℤ_[p], coeff I (c ^ p - seriesFrobenius p c) = (p : ℤ_[p]) * w := by
    intro I
    have h0 : π (coeff I (c ^ p - seriesFrobenius p c)) = 0 := by
      rw [← coeff_map, hmap, map_zero]
    have hk : coeff I (c ^ p - seriesFrobenius p c) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := h0
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hk
    obtain ⟨w, hw⟩ := hk
    exact ⟨w, hw⟩
  let w : padicIntMvPowerSeries p h := fun I => (hdiv I).choose
  refine ⟨w, ?_⟩
  ext I
  rw [coeff_C_mul]
  exact (hdiv I).choose_spec

theorem const_frob (c : padicIntMvPowerSeries p h) :
    constantCoeff (seriesFrobenius p c) = constantCoeff c := by
  have hc : c = C (constantCoeff c) + (c - C (constantCoeff c)) := by ring
  conv_lhs => rw [hc]
  rw [seriesFrobenius, subst_add hasSubst_one_add_X_pow_sub_one₃, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero hasSubst_one_add_X_pow_sub_one₃ (fun i => by rw [scaledLogCoeff_def]; simp)
      (by simp), add_zero]

theorem seriesFrobenius_mul (c c' : padicIntMvPowerSeries p h) :
    seriesFrobenius p (c * c') = seriesFrobenius p c * seriesFrobenius p c' := by
  rw [seriesFrobenius, seriesFrobenius, seriesFrobenius, subst_mul hasSubst_one_add_X_pow_sub_one₃]

theorem binomialPower_pow_nat (j : Fin h) (m : ℤ_[p]) (n : ℕ) :
    (onePlusXPadicPow p j m) ^ n = onePlusXPadicPow p j ((n : ℤ_[p]) * m) := by
  induction n with
  | zero => simp [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_zero_eq_one]
  | succ n ih =>
    rw [pow_succ, ih, ← AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_add_eq_mul]
    congr 1
    push_cast
    ring

theorem subst_mulP_binomialPower (j : Fin h) (m : ℤ_[p]) :
    subst (fun i : Fin h => (onePlusXPadicPow p i (p : ℤ_[p]) - 1 : padicIntMvPowerSeries p h)) (onePlusXPadicPow p j m) =
      onePlusXPadicPow p j ((p : ℤ_[p]) * m) := by
  have e := AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_p_pow_mul (p := p) (h := h) j 1 m
  rw [pow_one, pow_one] at e
  have hX : HasSubst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X j
  rw [e, onePlusXPadicPow, subst_comp_subst_apply hX hasSubst_one_add_X_pow_sub_one₃]
  congr 1
  funext _
  rw [subst_X hasSubst_one_add_X_pow_sub_one₃, scaledLogCoeff_def]

theorem seriesFrobenius_galoisSubst_comm (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)
    (c : padicIntMvPowerSeries p h) : seriesFrobenius p (latticeActionSubst p act σ c) = latticeActionSubst p act σ (seriesFrobenius p c) := by
  have hs := AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.sub_hs p (latticeActionMatrixEntry p act σ)
  rw [seriesFrobenius, seriesFrobenius, latticeActionSubst, latticeActionSubst, subst_comp_subst_apply hs hasSubst_one_add_X_pow_sub_one₃,
    subst_comp_subst_apply hasSubst_one_add_X_pow_sub_one₃ hs]
  congr 1
  funext i
  rw [scaledLogCoeff_def, ← coe_substAlgHom hs, map_sub, map_pow, map_add, map_one,
    coe_substAlgHom hs, subst_X hs, ← coe_substAlgHom hasSubst_one_add_X_pow_sub_one₃, map_sub, map_prod, map_one,
    coe_substAlgHom hasSubst_one_add_X_pow_sub_one₃, add_sub_cancel, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [subst_mulP_binomialPower, binomialPower_pow_nat]

theorem isUnit_seriesFrobenius {c : padicIntMvPowerSeries p h} (hc : IsUnit c) : IsUnit (seriesFrobenius p c) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, const_frob]
  exact hc.map _

theorem exists_isFrobeniusLog (hp : p ≠ 2) (c : padicIntMvPowerSeries p h) (hc : IsUnit c) : ∃ ν, isFrobeniusLog p c ν := by
  obtain ⟨w, hw⟩ := pow_sub_seriesFrobenius_dvd c
  have hu := isUnit_seriesFrobenius hc
  set y : padicIntMvPowerSeries p h := w * ↑(hu.unit⁻¹) with hy
  obtain ⟨ν, hν⟩ := isScaledLog_ex y
  refine ⟨ν, y, ?_, hν⟩
  have h1 : seriesFrobenius p c * ↑(hu.unit⁻¹) = 1 := hu.mul_val_inv
  have h2 : c ^ p = seriesFrobenius p c + C (p : ℤ_[p]) * w := by rw [← hw]; ring
  rw [h2, hy]
  linear_combination (-(C (p : ℤ_[p]) * w)) * h1

theorem y_uniq {c y y' : padicIntMvPowerSeries p h} (hc : IsUnit c)
    (h1 : c ^ p = seriesFrobenius p c * (1 + C (p : ℤ_[p]) * y))
    (h2 : c ^ p = seriesFrobenius p c * (1 + C (p : ℤ_[p]) * y')) : y = y' := by
  have hu := isUnit_seriesFrobenius hc
  have e := hu.mul_left_cancel (h1.symm.trans h2)
  have hp0 : (C (p : ℤ_[p]) : padicIntMvPowerSeries p h) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    rw [constantCoeff_C, map_zero] at this
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)
  exact mul_left_cancel₀ hp0 (add_left_cancel e)

theorem isFrobeniusLog_unique {c ν ν' : padicIntMvPowerSeries p h} (hc : IsUnit c) (h1 : isFrobeniusLog p c ν)
    (h2 : isFrobeniusLog p c ν') : ν = ν' := by
  obtain ⟨y, hy, hr⟩ := h1
  obtain ⟨y', hy', hr'⟩ := h2
  rw [y_uniq hc hy hy'] at hr
  exact isScaledLog_uniq hr hr'

theorem isFrobeniusLog_mul (hp : p ≠ 2) {c c' ν ν' : padicIntMvPowerSeries p h} (hc : IsUnit c) (hc' : IsUnit c')
    (h1 : isFrobeniusLog p c ν) (h2 : isFrobeniusLog p c' ν') : isFrobeniusLog p (c * c') (ν + ν') := by
  obtain ⟨y1, hy1, hr1⟩ := h1
  obtain ⟨y2, hy2, hr2⟩ := h2
  set y3 := y1 + y2 + C (p : ℤ_[p]) * y1 * y2 with hy3
  obtain ⟨ν3, hr3⟩ := isScaledLog_ex y3
  have heq : ν + ν' = ν3 := by
    rw [← sub_eq_zero]
    refine series_eq_zero_of_forall_pow_dvd fun M => ?_
    obtain ⟨K0, hK0⟩ := exists_scaledLogCoeff_tail_le (p := p) M
    obtain ⟨w1, e1⟩ := sub_scaledLogPartialSum_dvd_pow hr1 M K0 hK0 K0 le_rfl
    obtain ⟨w2, e2⟩ := sub_scaledLogPartialSum_dvd_pow hr2 M K0 hK0 K0 le_rfl
    obtain ⟨w3, e3⟩ := sub_scaledLogPartialSum_dvd_pow hr3 M K0 hK0 K0 le_rfl
    obtain ⟨w4, e4⟩ := scaledLogPartialSum_add (p := p) M K0 hK0 K0 le_rfl y1 y2
    refine ⟨w1 + w2 - w3 - w4, ?_⟩
    linear_combination e1 + e2 - e3 - e4
  rw [← heq] at hr3
  refine ⟨y3, ?_, hr3⟩
  rw [mul_pow, hy1, hy2, seriesFrobenius_mul, hy3]
  ring

theorem galoisSubst_eq_substAlgHom (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p) :
    latticeActionSubst p act σ = ⇑(substAlgHom (R := ℤ_[p]) (AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.sub_hs p (latticeActionMatrixEntry p act σ))) := by
  funext f
  rw [latticeActionSubst, coe_substAlgHom]

theorem isFrobeniusLog_galoisSubst (hp : p ≠ 2) (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) {c ν : padicIntMvPowerSeries p h} (hc : IsUnit c) (h1 : isFrobeniusLog p c ν) :
    isFrobeniusLog p (latticeActionSubst p act σ c) (latticeActionSubst p act σ ν) := by
  obtain ⟨y, hy, hr⟩ := h1
  have hS := galoisSubst_eq_substAlgHom act σ
  set S := substAlgHom (R := ℤ_[p]) (AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.sub_hs p (latticeActionMatrixEntry p act σ)) with hSdef
  have hSC : ∀ a : ℤ_[p], S (C a) = C a := fun a => by
    rw [← hS, latticeActionSubst, subst_C]
  obtain ⟨ν4, hr4⟩ := isScaledLog_ex (S y)
  have hQ : ∀ K, S (scaledLogPartialSum p K y) = scaledLogPartialSum p K (S y) := by
    intro K
    simp only [scaledLogPartialSum, map_sum, map_mul, map_pow, hSC]
  have heq : S ν = ν4 := by
    rw [← sub_eq_zero]
    refine series_eq_zero_of_forall_pow_dvd fun M => ?_
    obtain ⟨K0, hK0⟩ := exists_scaledLogCoeff_tail_le (p := p) M
    obtain ⟨w1, e1⟩ := sub_scaledLogPartialSum_dvd_pow hr M K0 hK0 K0 le_rfl
    obtain ⟨w4, e4⟩ := sub_scaledLogPartialSum_dvd_pow hr4 M K0 hK0 K0 le_rfl
    refine ⟨S w1 - w4, ?_⟩
    have e1' := congrArg S e1
    rw [map_sub, map_mul, hSC, hQ] at e1'
    linear_combination e1' - e4
  rw [hS, heq]
  refine ⟨S y, ?_, hr4⟩
  have e := congrArg S hy
  rw [map_pow, map_mul, map_add, map_one, map_mul, hSC] at e
  rw [e, ← hS, seriesFrobenius_galoisSubst_comm]

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
