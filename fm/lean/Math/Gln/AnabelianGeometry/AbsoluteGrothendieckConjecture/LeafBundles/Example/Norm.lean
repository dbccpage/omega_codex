import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.RankOneBase

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem rankOneBase_vr (P : discreteValuedGaloisData p Cp G) : (rankOneBase P).vr = 1 := rfl

theorem rankOneBase_be (P : discreteValuedGaloisData p Cp G) (a : padicRationalSpace p 1) : (rankOneBase P).be a = P.ιq (a 0) := by
  show ∑ j : Fin (0 + 1), rankOneCoordinateHom P a * 1 = P.ιq (a 0)
  simp [rankOneCoordinateHom_apply]

theorem rankOneBase_gnorm (P : discreteValuedGaloisData p Cp G) (a : padicRationalSpace p 1) : (rankOneBase P).gnorm a = ‖a 0‖ := by
  have key : ∀ i, (rankOneBase P).rad i * ‖(rankOneBase P).lin a i‖ = ‖a 0‖ := by
    intro i
    induction i using Fin.cases with
    | zero =>
      simp only [W4Base.rad, W4Base.lin, Fin.cons_zero, rankOneBase_vr, rankOneBase_be, norm_one,
        one_mul, P.ιq_norm]
    | succ k => exact Fin.elim0 k
  unfold W4Base.gnorm
  simp only [key]
  have : Nonempty (Fin (rankOneBase P).g) := ⟨0⟩
  exact ciSup_const

theorem expConvergenceRadius_pos₃ : 0 < expConvergenceRadius p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact Real.rpow_pos_of_pos hp0 _

theorem expConvergenceRadius_le_one₂ : expConvergenceRadius p ≤ 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  apply Real.rpow_le_one_of_one_le_of_nonpos hp.le
  rw [neg_div]
  exact neg_nonpos.mpr (div_nonneg zero_le_one (by linarith))

theorem padic_norm_ne_expConvergenceRadius (hp2 : p ≠ 2) (x : ℚ_[p]) : ‖x‖ ≠ expConvergenceRadius p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  intro h
  by_cases hx : x = 0
  · rw [hx, norm_zero] at h
    have := expConvergenceRadius_pos₃ (p := p)
    linarith
  · rw [Padic.norm_eq_zpow_neg_valuation hx, expConvergenceRadius, ← Real.rpow_intCast] at h
    have hl := congrArg Real.log h
    rw [Real.log_rpow hp0, Real.log_rpow hp0] at hl
    have hlog : Real.log p ≠ 0 := (Real.log_pos hp).ne'
    have h3 : ((-x.valuation : ℤ) : ℝ) = -1 / ((p : ℝ) - 1) := mul_right_cancel₀ hlog hl
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h3' : (x.valuation : ℝ) = 1 / ((p : ℝ) - 1) := by
      rw [neg_div] at h3
      push_cast at h3
      linarith
    have h4 : ((((p : ℤ) - 1) * x.valuation : ℤ) : ℝ) = 1 := by
      push_cast
      rw [h3', one_div, mul_inv_cancel₀ hp1]
    have h5 : ((p : ℤ) - 1) * x.valuation = 1 := by exact_mod_cast h4
    have h6 := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h5)
    omega

theorem norm_le_one_of_lt_expConvergenceRadius (a : padicRationalSpace p 1) (ha : ‖a 0‖ < expConvergenceRadius p) : ∀ i, ‖a i‖ ≤ (p : ℝ) ^ 0 := by
  intro i
  induction i using Fin.cases with
  | zero => rw [pow_zero]; exact (ha.trans_le expConvergenceRadius_le_one₂).le
  | succ k => exact Fin.elim0 k

theorem rankOneBase_normHypotheses (P : discreteValuedGaloisData p Cp G) (hp2 : p ≠ 2) : W4Norm (rankOneBase P) where
  pos := by
    intro a ha h0
    have h1 : ‖(show padicRationalSpace p 1 from a) 0‖ = 0 := (rankOneBase_gnorm P a).symm.trans h0
    exact ha (padicRationalSpace_one_eq_zero a (norm_eq_zero.mp h1))
  ne_expConvergenceRadius := fun a h => padic_norm_ne_expConvergenceRadius hp2 ((show padicRationalSpace p 1 from a) 0) ((rankOneBase_gnorm P a).symm.trans h)
  T_sub := ⟨0, fun a ha => norm_le_one_of_lt_expConvergenceRadius a (by
    have h : (rankOneBase P).gnorm a < expConvergenceRadius p := ha
    exact (rankOneBase_gnorm P a).symm.trans_lt h)⟩

theorem rankOneBase_taAreMonomialVariables (P : discreteValuedGaloisData p Cp G) : (rankOneBase P).taAreMonomialVariables := fun i => Fin.elim0 i

theorem exists_rankOne_base (P : discreteValuedGaloisData p Cp G) (hp2 : p ≠ 2) :
    ∃ S : W4Base p Cp G, W4Norm S ∧ S.taAreMonomialVariables ∧ S.h = 1 ∧ S.K' = P.K' ∧ S.C = ⊤ ∧ S.F' = ⊤ :=
  ⟨rankOneBase P, rankOneBase_normHypotheses P hp2, rankOneBase_taAreMonomialVariables P, rfl, rfl, rfl, rfl⟩

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
