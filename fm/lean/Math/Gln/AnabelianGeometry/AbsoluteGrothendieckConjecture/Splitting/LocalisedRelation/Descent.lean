import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.LocalisedRelation.OrderFiltration

namespace AbsoluteGrothendieck.WeightTowerSplitting.R1
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.T0

variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

noncomputable def variablesIdeal (p : ℕ) [Fact p.Prime] (h : ℕ) : Ideal (padicIntMvPowerSeries p h) := RingHom.ker constantCoeff

noncomputable def complexPadicSpan (J : Submodule (padicIntMvPowerSeries p h) (Fin R → padicIntMvPowerSeries p h)) : Submodule ℂ_[p] (Fin R → padicComplexPowerSeries p h) :=
  Submodule.span ℂ_[p] {v | ∃ z ∈ J, v = fun r => zA p (z r)}

theorem X_mem_variablesIdeal (l : Fin h) : (X l : padicIntMvPowerSeries p h) ∈ variablesIdeal p h := by simp [variablesIdeal]

theorem mem_variablesIdeal_pow_smul_top_of_orderFiltration (j : ℕ) {v : Fin R → padicIntMvPowerSeries p h} (hv : v ∈ orderFiltration ℤ_[p] h R j) :
    v ∈ variablesIdeal p h ^ j • (⊤ : Submodule (padicIntMvPowerSeries p h) (Fin R → padicIntMvPowerSeries p h)) := by
  induction j generalizing v with
  | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; trivial
  | succ j ih =>
    obtain ⟨u, hu, rfl⟩ := exists_eq_sum_X_smul_of_mem_orderFiltration_succ hv
    rw [pow_succ', Submodule.mul_smul]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem_smul (X_mem_variablesIdeal l) (ih (hu l))

theorem exists_integral_multiple_retraction_mem (J : Submodule (padicIntMvPowerSeries p h) (Fin R → padicIntMvPowerSeries p h)) (lam : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p])
    {v : Fin R → padicComplexPowerSeries p h} (hv : v ∈ complexPadicSpan J) (c : ℂ_[p]) : ∃ b : ℤ_[p], b ≠ 0 ∧ ∃ z ∈ J, ∀ r e,
      (b : ℚ_[p]) * lam (c * coeff e (v r)) = ((coeff e (z r) : ℤ_[p]) : ℚ_[p]) := by
  induction hv using Submodule.span_induction generalizing c with
  | zero => exact ⟨1, one_ne_zero, 0, zero_mem _, fun r e => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, z, hz, e1⟩ := hx c
    obtain ⟨b', hb', z', hz', e2⟩ := hy c
    refine ⟨b * b', mul_ne_zero hb hb', (C b' : padicIntMvPowerSeries p h) • z + (C b : padicIntMvPowerSeries p h) • z',
      add_mem (J.smul_mem _ hz) (J.smul_mem _ hz'), fun r e => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, coeff_C_mul, mul_add]
    push_cast
    rw [← e1, ← e2]; ring
  | smul a x _ hx =>
    obtain ⟨b, hb, z, hz, e1⟩ := hx (c * a)
    exact ⟨b, hb, z, hz, fun r e => by rw [← e1]; simp [mul_assoc]⟩
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨⟨t, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) (lam c)
    refine ⟨s, nonZeroDivisors.ne_zero s.2, (C t : padicIntMvPowerSeries p h) • z, J.smul_mem _ hz, fun r e => ?_⟩
    have e1 : c * coeff e (zA p (z r)) = ((coeff e (z r) : ℤ_[p]) : ℚ_[p]) • c := by
      rw [coeff_map, Algebra.smul_def, mul_comm]; rfl
    have e2 : lam c * ((s : ℤ_[p]) : ℚ_[p]) = (t : ℚ_[p]) := hs
    simp only [Pi.smul_apply, smul_eq_mul, coeff_C_mul]
    rw [e1, map_smul, smul_eq_mul]
    push_cast
    rw [← e2]; ring

theorem exists_smul_eq_sum_X_smul_descent (J : Submodule (padicIntMvPowerSeries p h) (Fin R → padicIntMvPowerSeries p h)) {ρ : Fin R → padicIntMvPowerSeries p h} (hρ : ρ ∈ J)
    (hj : ∀ j, (fun r => zA p (ρ r)) ∈ complexPadicSpan (variablesIdeal p h • J) ⊔ orderFiltration ℂ_[p] h R (j + 2)) :
    ∃ (g : padicIntMvPowerSeries p h) (m : Fin h → Fin R → padicIntMvPowerSeries p h), constantCoeff g ≠ 0 ∧ (∀ l, m l ∈ J) ∧
      g • ρ = ∑ l, (X l : padicIntMvPowerSeries p h) • m l := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (variablesIdeal p h) J
  obtain ⟨lam, hlam⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ_[p] ℂ_[p])
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ_[p] ℂ_[p]).injective)
  obtain ⟨v, hv, u, hu, e⟩ := Submodule.mem_sup.mp (hj k)
  obtain ⟨b, hb, z, hz, e1⟩ := exists_integral_multiple_retraction_mem _ lam hv 1
  have h1 : (C b : padicIntMvPowerSeries p h) • ρ - z ∈ orderFiltration ℤ_[p] h R (k + 2) := fun r I hI => by
    have e2 : coeff I (v r) = algebraMap ℚ_[p] ℂ_[p] ((coeff I (ρ r) : ℤ_[p]) : ℚ_[p]) := by
      have := congrArg (fun x => coeff I (x r)) e
      simp only [Pi.add_apply, map_add, hu r I hI, add_zero, coeff_map] at this
      exact this
    have e3 := e1 r I
    rw [one_mul, e2, show lam (algebraMap ℚ_[p] ℂ_[p] _) = _ from LinearMap.congr_fun hlam _] at e3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, coeff_C_mul, sub_eq_zero]
    exact Subtype.ext e3
  have h2 : (C b : padicIntMvPowerSeries p h) • ρ - z ∈ variablesIdeal p h ^ (k + 2) • ⊤ ⊓ J :=
    ⟨mem_variablesIdeal_pow_smul_top_of_orderFiltration _ h1, sub_mem (J.smul_mem _ hρ) (Submodule.smul_le_right hz)⟩
  rw [hk (k + 2) (by omega), Nat.add_sub_cancel_left] at h2
  have h3 : (C b : padicIntMvPowerSeries p h) • ρ ∈ variablesIdeal p h • J := by
    have := add_mem (Submodule.smul_mono (Ideal.pow_le_self two_ne_zero) inf_le_right h2) hz
    rwa [sub_add_cancel] at this
  have h4 : ∀ x ∈ variablesIdeal p h • J, ∃ m : Fin h → Fin R → padicIntMvPowerSeries p h, (∀ l, m l ∈ J) ∧
      x = ∑ l, (X l : padicIntMvPowerSeries p h) • m l := fun x hx => by
    refine Submodule.smul_induction_on hx (fun a ha y hy => ?_) ?_
    · obtain ⟨c, hc, -⟩ := exists_eq_sum_X_mul_of_coeff_eq_zero₂ 0 a (orderAtLeast_one_iff.mpr ha)
      exact ⟨fun l => c l • y, fun l => J.smul_mem _ hy, by rw [hc, Finset.sum_smul]; simp only [mul_smul]⟩
    · rintro _ _ ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩
      exact ⟨m + m', fun l => add_mem (hm l) (hm' l), by simp [Finset.sum_add_distrib]⟩
  obtain ⟨m, hm, e4⟩ := h4 _ h3
  exact ⟨C b, m, by simpa using hb, hm, e4⟩

end AbsoluteGrothendieck.WeightTowerSplitting.R1
