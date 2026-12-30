import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.LinearFunctionals

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F} {h : ℕ}
  {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]} {f : Fin h → V → ℂ_[p]} {k : Fin h → ℤ}

theorem ht_wt_eq (hP : Pair p ρ V act ab) (hk : ∀ i, WtA p (acW p ρ V) act.G (k i) (f i))
    {g : Fin h → Fin h → ℂ_[p]} (hfg : ∀ i, f i = ht_L p V ab (g i)) {σ : padicInertiaSubgroup p}
    (hσ : σ ∈ act.G) (i : Fin h) (a : padicRationalSpace p h) :
    ht_C (g i) (act σ a) = cyclotomicCharPow p σ (k i) * σ • ht_C (g i) a := by
  have hA := ht_expand (fun a => ht_C (g i) (act σ a)) (fun a b => by simp only [map_add])
    (fun q a => by simp only [map_smul]; exact ht_C_smul _ _ _) a
  have hB := ht_expand (fun a => cyclotomicCharPow p σ (k i) * σ • ht_C (g i) a)
    (fun a b => by simp only [map_add, cl_smul_add, mul_add])
    (fun q a => by simp only [ht_C_smul, cl_smul_mul, cl_smul_alg]; ring) a
  beta_reduce at hA hB
  rw [hA, hB]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  obtain ⟨w, hw, hwab⟩ := hP.2.2.2.1 (Pi.single j 1)
  have hcast : (Pi.single j 1 : padicRationalSpace p h) = fun m => ((ab w m : ℤ_[p]) : ℚ_[p]) := by
    rw [hwab, coe_pi_single_one]
  have hm : ρ ⟨σ, hP.1 hσ⟩ w ∈ V := (hP.2.1 ⟨σ, hP.1 hσ⟩ hσ w).2 hw
  have hact : act σ (Pi.single j 1) = fun m => ((ab (ρ ⟨σ, hP.1 hσ⟩ w) m : ℤ_[p]) : ℚ_[p]) := by
    funext m; rw [hcast]; exact (hP.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ w hw m).symm
  rw [hact, hcast]
  rw [show (fun m => ((ab (ρ ⟨σ, hP.1 hσ⟩ w) m : ℤ_[p]) : ℚ_[p])) =
      (fun m => ((ab ((⟨_, hm⟩ : V) : F) m : ℤ_[p]) : ℚ_[p])) from rfl, ht_C_cast,
    show (fun m => ((ab w m : ℤ_[p]) : ℚ_[p])) =
      (fun m => ((ab ((⟨w, hw⟩ : V) : F) m : ℤ_[p]) : ℚ_[p])) from rfl, ht_C_cast]
  have := hk i σ hσ ⟨w, hw⟩
  rw [restrictedAction_eq_of_mem p ρ (hP.1 hσ) ⟨w, hw⟩ hm, hfg i] at this
  exact this

theorem ht_chi_one (σ : padicInertiaSubgroup p) : cyclotomicCharPow p σ 1 = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) := by
  rw [cyclotomicCharPow, zpow_one]

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
