import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.EigenhomomorphismsKillCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem eigenhomKillsCusps_holds_atEveryPrime : EigenhomKillsCuspsAtEveryPrime p := by
  intro hLOC H0 F _ _ _ _ _ _ ρ g n α β x hyp M H k φ hMn hMo hH hHH0 hφ hk d hd
  choose e he he1 _ using hyp.2.2
  obtain ⟨H', hH', hH'0, hL⟩ := hLOC H0 F ρ g n α β x hyp e he he1 M hMn hMo
  obtain ⟨c, t, hd⟩ := hd
  rw [← he1 c] at hd
  obtain ⟨a, ha⟩ := cyc_range p (e c) (he c) t d hd
  have haM : t * e c (Multiplicative.ofAdd a) * t⁻¹ ∈ M := ha ▸ d.2
  have hda : d = ⟨_, haM⟩ := Subtype.ext ha
  refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_holds_atEveryPrime hyp.1.1) (H ⊓ H') (by rw [Subgroup.coe_inf]; exact hH.inter hH')
    (1 - k) (by omega) _ ?_
  intro σ hσ
  set σ0 : H0 := ⟨σ, hHH0 hσ.1⟩ with hσ0
  obtain ⟨h1, h2⟩ := hL σ0 hσ.2
  obtain ⟨s, hs, hs'⟩ := h2 c
  obtain ⟨hu, hφu⟩ := hom_conj_padic_power_mul p M hMo hφ.1 (e c) (he c) t a haM (inertiaCyclotomicCharVal p σ)
  have hw : t * ((t⁻¹ * ρ σ0 t) * s) * t⁻¹ ∈ M := hMn.conj_mem _ (M.mul_mem (h1 t) hs) t
  have hρ : ρ σ0 (d : F) = (t * ((t⁻¹ * ρ σ0 t) * s) * t⁻¹) *
      (t * e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * a)) * t⁻¹) *
      (t * ((t⁻¹ * ρ σ0 t) * s) * t⁻¹)⁻¹ := by
    rw [ha, map_mul, map_mul, map_inv, hs']
    show _ * (s * e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * a)) * s⁻¹) * _ = _
    generalize e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * a)) = y
    group
  have hρM : ρ σ0 (d : F) ∈ M := by
    rw [hρ]
    exact M.mul_mem (M.mul_mem hw hu) (M.inv_mem hw)
  have E1 := hφ.2 σ0 hσ.1 d hρM
  have E2 : φ ⟨_, hρM⟩ = φ ⟨_, hu⟩ := by
    rw [← cpHom_map_conj p hφ.1 ⟨_, hw⟩ ⟨_, hu⟩]
    congr 1
    exact Subtype.ext hρ
  rw [E2, hφu, ← hda] at E1
  have E3 : cyclotomicCharPow p σ 1 * φ d = cyclotomicCharPow p σ k * σ • φ d := by
    simp only [cyclotomicCharPow, zpow_one]
    exact E1
  have h3 := congrArg (fun z => cyclotomicCharPow p σ (-k) * z) E3
  simp only [← mul_assoc, chiPow_add, neg_add_cancel, chiPow_zero, one_mul] at h3
  rw [← h3]
  congr 2
  ring

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights
