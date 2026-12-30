import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.ScalingStatement

namespace AbsoluteGrothendieck.W72.Iso
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}

theorem sc_E (la : Fin (d + 1) → ℂ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e (fun l => la l • c l) th = senDerivation₂ p d e c (fun l => MvPowerSeries.C (la l) * th l) := by
  funext f
  simp only [senDerivation₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [AddMonoidHom.smul_apply, smul_eq_mul, map_mul]
  ring

theorem sc_log (la : Fin (d + 1) → ℂ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (u : Fin e → padicComplexPowerSeries p (d + 1 + e)) :
    isLogHodgeTateDecomposition p d e (fun l => la l • c l) up th u ↔
      isLogHodgeTateDecomposition p d e c up (fun l => MvPowerSeries.C (la l) * th l) u := by
  unfold isLogHodgeTateDecomposition
  have key : ∀ i : Fin (d + 1 + e), ∑ j, MvPowerSeries.C ((la j • c j) (Pi.single i 1)) * th j =
      ∑ j, MvPowerSeries.C (c j (Pi.single i 1)) * (MvPowerSeries.C (la j) * th j) := fun i =>
    Finset.sum_congr rfl fun j _ => by simp only [AddMonoidHom.smul_apply, smul_eq_mul, map_mul]; ring
  simp only [key]

theorem sc_HT {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {la : Fin (d + 1) → ℂ_[p]} (hla : ∀ l, la l ≠ 0)
    (hinv : ∀ (σ : padicInertiaSubgroup p) l, σ • la l = la l) (hH : openActionHodgeTateData p d e act c up) :
    openActionHodgeTateData p d e act (fun l => la l • c l) up := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hH
  refine ⟨h1, h2, fun j => ?_, h4, fun a ha => h5 a fun j => ?_, fun σ hσ j a => ?_, h7, fun lc lu hl => ?_⟩
  · show Continuous fun a => (la j • c j) a
    simp only [AddMonoidHom.smul_apply, smul_eq_mul]
    exact continuous_const.mul (h3 j)
  · have h0 := ha j
    simp only [AddMonoidHom.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (hla j)
  · simp only [AddMonoidHom.smul_apply, smul_eq_mul]
    rw [h6 σ hσ j a, show σ • (la j * c j a) = σ • la j * σ • c j a from smul_mul' σ _ _, hinv]
    ring
  · obtain ⟨hlc, hlu⟩ := h8 (fun j => lc j * la j) lu fun a => by
      rw [← hl a]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [AddMonoidHom.smul_apply, smul_eq_mul]
      ring
    refine ⟨funext fun j => ?_, hlu⟩
    have h0 := congrFun hlc j
    simp only [Pi.zero_apply] at h0 ⊢
    exact (mul_eq_zero.1 h0).resolve_right (hla j)

theorem sc_Sen {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {la : Fin (d + 1) → ℂ_[p]} (hla : ∀ l, la l ≠ 0)
    {R : ℕ} {H0 H1 : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} {n1 : ℕ} {c' : ℝ}
    (hS : isSenOperatorOnSeries p d e act c up H0 H1 U T n1 c') :
    isSenOperatorOnSeries p d e act (fun l => la l • c l) up H0 H1 U T n1 c' := by
  obtain ⟨h1, h2, h3, h4, ⟨th, u, hth⟩, h6⟩ := hS
  refine ⟨h1, h2, h3, h4, ⟨fun l => MvPowerSeries.C (la l)⁻¹ * th l, u, ?_⟩, fun th u hth => ?_⟩
  · rw [sc_log]
    convert hth using 1
    funext l
    simp only [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hla l), map_one, one_mul]
  · rw [sc_log] at hth
    obtain ⟨k1, k2⟩ := h6 _ u hth
    have hE := sc_E la c th
    refine ⟨fun σ hσ => by rw [hE]; exact k1 σ hσ, fun n => ?_⟩
    have k3 := k2 n
    unfold isSenOperatorAtRadius₄ at k3 ⊢
    rw [hE]
    exact k3

variable (p)

theorem bare_of_scale_forms : AbsoluteGrothendieck.W72.U.bareInvariantUnderScaling p := by
  intro d e R act c up U T la hla hinv hB
  obtain ⟨hHT, H0, H1, n1, c', hGal, hSen⟩ := hB
  exact ⟨sc_HT hla hinv hHT, H0, H1, n1, c', hGal, sc_Sen hla hSen⟩

end
end AbsoluteGrothendieck.W72.Iso
