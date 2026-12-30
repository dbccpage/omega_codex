import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.HodgeTateLatticeBase.Construction

namespace AbsoluteGrothendieck.MultivariableSenOperator.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {e : ℕ}
  {act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e))}
  {c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]} {up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])}

theorem baseOfHodgeTateLattice_C (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) :
    (baseOfHodgeTateLattice e act c0 up hHT N).C = ⊤ := rfl

theorem baseOfHodgeTateLattice_F' (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) :
    (baseOfHodgeTateLattice e act c0 up hHT N).F' = ⊤ := rfl

theorem baseOfHodgeTateLattice_chi (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) (σ : padicInertiaSubgroup p) :
    (baseOfHodgeTateLattice e act c0 up hHT N).chi σ = inertiaCyclotomicChar p σ := rfl

theorem baseOfHodgeTateLattice_ι (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) (a : ℤ_[p]) :
    (baseOfHodgeTateLattice e act c0 up hHT N).ι a = (rankOneBaseCp p).ι a := rfl

theorem baseOfHodgeTateLattice_h (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) :
    (baseOfHodgeTateLattice e act c0 up hHT N).h = 1 + e := rfl

theorem baseOfHodgeTateLattice_e (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) :
    (baseOfHodgeTateLattice e act c0 up hHT N).e = e := rfl

theorem baseOfHodgeTateLattice_d (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) :
    (baseOfHodgeTateLattice e act c0 up hHT N).d = 0 := rfl

theorem baseOfHodgeTateLattice_ta (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) (j : Fin ((baseOfHodgeTateLattice e act c0 up hHT N).d + 1)) :
    (baseOfHodgeTateLattice e act c0 up hHT N).ta j = 1 := rfl

theorem baseOfHodgeTateLattice_act (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) (σ : padicInertiaSubgroup p) (a : padicRationalSpace p (1 + e)) :
    (baseOfHodgeTateLattice e act c0 up hHT N).act σ a = act σ a := rfl

theorem baseOfHodgeTateLattice_c (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) (j : Fin ((baseOfHodgeTateLattice e act c0 up hHT N).d + 1))
    (a : padicRationalSpace p (1 + e)) : (baseOfHodgeTateLattice e act c0 up hHT N).c j a = c0 a := rfl

theorem baseOfHodgeTateLattice_up (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) (l : Fin e) (a : padicRationalSpace p (1 + e)) :
    (baseOfHodgeTateLattice e act c0 up hHT N).up l a = up l a := rfl

theorem baseOfHodgeTateLattice_vr (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) :
    (baseOfHodgeTateLattice e act c0 up hHT N).vr = 1 := rfl

theorem baseOfHodgeTateLattice_vr' (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) (l : Fin e) :
    (baseOfHodgeTateLattice e act c0 up hHT N).vr' l = (p : ℂ_[p]) ^ N := rfl

theorem baseOfHodgeTateLattice_K' (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) :
    (baseOfHodgeTateLattice e act c0 up hHT N).K' = (rankOneBaseCp p).K' := rfl

theorem baseOfHodgeTateLattice_be (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ)
    (a : padicRationalSpace p (baseOfHodgeTateLattice e act c0 up hHT N).h) :
    (baseOfHodgeTateLattice e act c0 up hHT N).be a = c0 a := by
  show ∑ j : Fin (0 + 1), c0 a * 1 = c0 a
  simp

theorem baseOfHodgeTateLattice_built (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) :
    isBaseBuiltFromLattice p e act c0 up (baseOfHodgeTateLattice e act c0 up hHT N) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl⟩

theorem baseOfHodgeTateLattice_sDom (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ)
    (hN : ∀ a l, ‖(p : ℂ_[p]) ^ N‖ * ‖up l a‖ ≤ ‖c0 a‖) :
    (baseOfHodgeTateLattice e act c0 up hHT N).sDom := by
  intro a l
  rw [baseOfHodgeTateLattice_be, baseOfHodgeTateLattice_vr, norm_one, one_mul]
  exact hN a l

theorem baseOfHodgeTateLattice_gnorm (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ)
    (hN : ∀ a l, ‖(p : ℂ_[p]) ^ N‖ * ‖up l a‖ ≤ ‖c0 a‖)
    (a : padicRationalSpace p (baseOfHodgeTateLattice e act c0 up hHT N).h) :
    (baseOfHodgeTateLattice e act c0 up hHT N).gnorm a = ‖c0 a‖ := by
  have h0 : (baseOfHodgeTateLattice e act c0 up hHT N).rad 0 * ‖(baseOfHodgeTateLattice e act c0 up hHT N).lin a 0‖ =
      ‖c0 a‖ := by
    simp only [W4Base.rad, W4Base.lin, Fin.cons_zero]
    rw [baseOfHodgeTateLattice_vr, baseOfHodgeTateLattice_be, norm_one, one_mul]
  have key : ∀ i, (baseOfHodgeTateLattice e act c0 up hHT N).rad i *
      ‖(baseOfHodgeTateLattice e act c0 up hHT N).lin a i‖ ≤ ‖c0 a‖ := by
    intro i
    refine Fin.cases h0.le (fun l => ?_) i
    simp only [W4Base.rad, W4Base.lin, Fin.cons_succ]
    exact hN a l
  unfold W4Base.gnorm
  refine le_antisymm (ciSup_le key) ?_
  rw [← h0]
  exact le_ciSup (Set.finite_range fun i => (baseOfHodgeTateLattice e act c0 up hHT N).rad i *
    ‖(baseOfHodgeTateLattice e act c0 up hHT N).lin a i‖).bddAbove 0

theorem baseOfHodgeTateLattice_W4Norm (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ)
    (hN : ∀ a l, ‖(p : ℂ_[p]) ^ N‖ * ‖up l a‖ ≤ ‖c0 a‖) (hNo : AvoidsExpRadiusMulPrimePowers p e c0) {m : ℝ}
    (hm : 0 < m) (hlow : ∀ a : padicRationalSpace p (1 + e), m * ‖a‖ ≤ ‖c0 a‖) :
    W4Norm (baseOfHodgeTateLattice e act c0 up hHT N) where
  pos := by
    intro a ha h0
    rw [baseOfHodgeTateLattice_gnorm hHT N hN] at h0
    exact ha (hHT.2.2.2.2.1 a (norm_eq_zero.mp h0))
  ne_expConvergenceRadius := by
    intro a h
    rw [baseOfHodgeTateLattice_gnorm hHT N hN] at h
    exact hNo a 0 (by rw [zpow_zero, mul_one]; exact h)
  T_sub := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (1 / m) hp1
    refine ⟨n0, fun a ha => ?_⟩
    have ha' : ‖c0 a‖ < expConvergenceRadius p := by
      have h1 : (baseOfHodgeTateLattice e act c0 up hHT N).gnorm a < expConvergenceRadius p := ha
      rwa [baseOfHodgeTateLattice_gnorm hHT N hN] at h1
    have h1 : m * ‖a‖ < 1 := (hlow a).trans_lt (ha'.trans_le expConvergenceRadius_le_one₂)
    have h2 : ‖a‖ < 1 / m := by
      rw [lt_div_iff₀ hm]
      linarith
    show ∀ i, ‖a i‖ ≤ (p : ℝ) ^ n0
    intro i
    exact (norm_le_pi_norm a i).trans (h2.trans hn0).le

theorem baseOfHodgeTateLattice_taAreMonomialVariables (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) :
    (baseOfHodgeTateLattice e act c0 up hHT N).taAreMonomialVariables := fun i => Fin.elim0 i

theorem exists_radius_and_lower_bound (hHT : isHodgeTateLatticeAction p e act c0 up) :
    ∃ (N : ℕ) (m : ℝ), 0 < m ∧ (∀ a : padicRationalSpace p (1 + e), m * ‖a‖ ≤ ‖c0 a‖) ∧
      ∀ a l, ‖(p : ℂ_[p]) ^ N‖ * ‖up l a‖ ≤ ‖c0 a‖ := by
  let P := galoisDataOfUnramifiedDiscrete (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p)
  obtain ⟨m, hm, M, -, hb⟩ := exists_norm_bounds_linear_forms P.ιq (ιq_cont P) P.ιq_norm c0 up hHT.2.2.1
    hHT.2.2.2.1 hHT.2.2.2.2.1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / m) hp1
  refine ⟨N, m, hm, fun a => (hb a).1, fun a l => ?_⟩
  have hpos : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (by linarith) N
  have hpn : ‖(p : ℂ_[p]) ^ N‖ = ((p : ℝ) ^ N)⁻¹ := by rw [norm_pow, P.norm_p, inv_pow]
  have h2 : M ≤ (p : ℝ) ^ N * m := by
    rw [div_lt_iff₀ hm] at hN
    linarith
  rw [hpn, inv_mul_le_iff₀ hpos]
  calc ‖up l a‖ ≤ M * ‖a‖ := (hb a).2 l
    _ ≤ ((p : ℝ) ^ N * m) * ‖a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg a)
    _ = (p : ℝ) ^ N * (m * ‖a‖) := mul_assoc _ _ _
    _ ≤ (p : ℝ) ^ N * ‖c0 a‖ := mul_le_mul_of_nonneg_left ((hb a).1) hpos.le

theorem existsWeightOneBase_holds : ExistsWeightOneBase := by
  intro p _ _ e act c0 up hHT hNo
  obtain ⟨N, m, hm, hlow, hN⟩ := exists_radius_and_lower_bound hHT
  exact ⟨baseOfHodgeTateLattice e act c0 up hHT N, baseOfHodgeTateLattice_built hHT N,
    baseOfHodgeTateLattice_W4Norm hHT N hN hNo hm hlow, baseOfHodgeTateLattice_sDom hHT N hN, baseOfHodgeTateLattice_taAreMonomialVariables hHT N⟩

end

end AbsoluteGrothendieck.MultivariableSenOperator.Base
