import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.ZerothMoment
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.ConditionalTheorem

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem gt_id_any_atEveryPrime (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (j : ℕ) (Q : Dist p F) (hQ : IsMomentDistribution p ρ j Q)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) (χ : V →* ℂ_[p]ˣ) (hχ : IsPPowerOrderChar p V χ)
    (ψ' : LocallyConstant F ℂ_[p]) (hψ' : IsChr p V ψ')
    (hψχ : ∀ v : V, ψ' v = (((χ v)⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) (e : ℕ) (ks : Fin e → ℤ)
    (hW : HasCohomologyWeights p ρ V χ e ks) :
    (V.index : ℂ_[p]) * Q ψ' = ∑ i, ((ks i : ℤ) : ℂ_[p]) ^ j := by
  have hTH : SurfaceSenOperatorExistsAtEveryPrime p := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_main_atEveryPrime p
  have hKo : IsOpen ((AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.characterKernel₂ p V ψ' hψ' : Subgroup F) : Set F) :=
    hV.inter (ψ'.isLocallyConstant.isOpen_fiber 1)
  obtain ⟨hNo, hNn, hNK⟩ := normalCore_isOpen_normal_le (AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.characterKernel₂ p V ψ' hψ') hKo
  obtain ⟨hfd, hTh, -, -, hc⟩ := hTH H0 F ρ hG _ hNn hNo
  have := hfd
  have hNV : (AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.characterKernel₂ p V ψ' hψ').normalCore ≤ V := fun x hx => (hNK hx).1
  have hN1 : ∀ n ∈ (AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.characterKernel₂ p V ψ' hψ').normalCore, ψ' n = 1 := fun x hx => (hNK hx).2
  obtain ⟨E, hE, hE1, hE2⟩ := id_key p ρ j Q hQ V ψ' hψ' _ hNn hNo hNV hN1
    (fun d => ⟨(hc d).1, (hc d).2.1⟩)
  obtain ⟨f, hind, hspan, hf⟩ := id_res p ρ V hV χ hχ ψ' hψ' hψχ e ks hW _ hNn hNo hNV hN1
    (fun H hK => id_keep p ρ V χ ψ' hψ' hψχ H hK) _ (AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.senOp_spec_of_exists p hTh)
  rw [hE]
  exact id_trace _ _ (idW p V _ ψ') f _ hE1 hE2 hspan hind hf j

theorem zerothMoment_eq_two_smul_haar_add_delta_atEveryPrime (hLef : LefschetzTraceEqTwo p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (Q₀ Ha : Dist p F)
    (hQ₀ : IsMomentDistribution p ρ 0 Q₀) (hHa : gt_IsHaar p Ha) :
    Q₀ = (2 : ℂ_[p]) • Ha +
      ((Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : ℂ_[p]) - 2) • gt_delta p F := by
  have hTH := AbsoluteGrothendieck.SenOperatorClosedSurface.Final.surfaceSenOperatorExists_holds_atEveryPrime p
  refine gt_dist_ext p _ _ fun N hn hN d f hf => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, gt_delta_apply,
    smul_eq_mul, smul_eq_mul, hHa N hn hN d f hf, hQ₀ N hn hN d f hf]
  obtain ⟨hfd, -, -, -, hC⟩ := hTH H0 F ρ hG N hn hN
  obtain ⟨⟨c, hc⟩, huc, -⟩ := hC d
  unfold cosetMoment
  rw [pow_zero, one_mul, AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem.conjOp_eq p N d c hc huc]
  have hi : (N.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (AbsoluteGrothendieck.SecondMomentModules.index_ne_zero_of_isOpen₂ N hN)
  by_cases hd : d ∈ N
  · have hf1 : f 1 = 1 := (hf 1).1 (by
      show d⁻¹ * 1 ∈ N
      rw [mul_one]
      exact N.inv_mem hd)
    rw [AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments.surface_conjPullback_eq_one_of_mem p N d hd c hc, LinearMap.trace_one, hf1]
    have hrh := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.riemannHurwitzSurfaceGroup_holds p F hG.2.2.1 hG.2.2.2.1 N hn hN
    have hrh' : (Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p N) : ℂ_[p]) + 2 * N.index =
        2 + N.index * Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) := by exact_mod_cast hrh
    have hfN : (Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p N) : ℂ_[p]) =
        2 + N.index * ((Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : ℂ_[p]) - 2) := by
      linear_combination hrh'
    rw [hfN]
    field_simp
  · have hf1 : f 1 = 0 := (hf 1).2 (by
      show ¬ d⁻¹ * 1 ∈ N
      rw [mul_one]
      intro h
      exact hd (by simpa using N.inv_mem h))
    rw [hLef F hG.2.2.1 hG.2.2.2.1 N hn hN d c hd hc, hf1]
    field_simp
    ring

open scoped Classical in
theorem index_mul_zerothMoment_character_atEveryPrime (hLef : LefschetzTraceEqTwo p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (Q₀ Ha : Dist p F)
    (hQ₀ : IsMomentDistribution p ρ 0 Q₀) (hHa : gt_IsHaar p Ha) (V : Subgroup F) (hV : IsOpen (V : Set F))
    (ψ : LocallyConstant F ℂ_[p]) (hψ : IsChr p V ψ) :
    (V.index : ℂ_[p]) * Q₀ ψ = 2 * (if ∀ x ∈ V, ψ x = 1 then 1 else 0) +
      V.index * ((Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : ℂ_[p]) - 2) := by
  rw [zerothMoment_eq_two_smul_haar_add_delta_atEveryPrime p hLef ρ hG Q₀ Ha hQ₀ hHa, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, gt_delta_apply, hψ.2.1, smul_eq_mul, smul_eq_mul, mul_one,
    ← gt_haar_chr p Ha hHa V hV ψ hψ]
  ring

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
