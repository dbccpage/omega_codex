import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.Assembly

namespace AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem senOp_eq {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (N : Subgroup F) (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (hTh : ThSpec p ρ N Th) (hu : ∀ Th Th', ThSpec p ρ N Th → ThSpec p ρ N Th' → Th = Th') :
    SenOp p ρ N = Th := by
  classical
  have h : ∃ Th, ThSpec p ρ N Th := ⟨Th, hTh⟩
  unfold SenOp
  rw [dif_pos h]
  exact hu _ _ h.choose_spec hTh

theorem conjOp_eq {F : Type} [Group F] [TopologicalSpace F] (N : Subgroup F) (d : F)
    (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hc : CSpecC p N d c)
    (hu : ∀ c c', CSpecC p N d c → CSpecC p N d c' → c = c') : ConjOp p N d = c := by
  classical
  have h : ∃ c, CSpecC p N d c := ⟨c, hc⟩
  unfold ConjOp
  rw [dif_pos h]
  exact hu _ _ h.choose_spec hc

theorem one_mem_inertia_Iset {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) : (1 : H0) ∈ NearIdentityGaloisElements p ρ := by
  refine ⟨?_, fun x => ?_⟩
  · simp [cyclotomicCharPadicInt₃, U2]
  · simp [map_one]

theorem gal_of (hTop : AutomorphismFamilyMoments p) (hPolynomialPresentation : AbsoluteGrothendieck.ScaledProcyclicMoments.PresentationImpHypotheses p) (hTH : TH_Cut p)
    (hQEX : MomentDistributionExists p) (hINV : InvarianceStep p) (hcharTransformInt : CharacterTransformIntegral p) (hB : B_Cut p) (hE : E_Cut p)
    (hPRO : ActionContinuousProP p) (hFAM : FamilyHypotheses p) : GaloisTheoryStatement p := by
  intro H0 F _ _ _ _ _ _ ρ hG N hN hNo j d Th c hj hTh hc hmiss
  obtain ⟨hfd, -, huTh, -, hC⟩ := hTH H0 F ρ hG N hN hNo
  refine ⟨hfd, ?_⟩
  obtain ⟨-, huc, -⟩ := hC d
  obtain ⟨Q, hQ⟩ := hQEX H0 F ρ hG j
  obtain ⟨f, hf⟩ := AbsoluteGrothendieck.SecondMomentModules.exists_locallyConstant_isInd_coset p N hNo d
  have hsch := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hG.2.2.1 hG.2.2.2.1
  have hzero : Q f = 0 := by
    refine hTop F (NearIdentityGaloisElements p ρ) (fun a => ρ a.1) (fun a => cyclotomicCharPadicInt₃ p a.1) Q j
      (fun a => (hPRO H0 F ρ hG a.1).1) hG.2.2.1 (fun a => a.2.1) (fun V hV => ?_)
      (hINV H0 F ρ hG j Q hQ) f ?_
    · have hP := fun (a : NearIdentityGaloisElements p ρ) => hPolynomialPresentation F (ρ a.1) (hPRO H0 F ρ hG a.1).1
        ((hPRO H0 F ρ hG a.1).2 a.2) (fun V' hV' => Or.inr (hsch V' hV')) V hV
      have a0 : NearIdentityGaloisElements p ρ := ⟨1, one_mem_inertia_Iset p ρ⟩
      exact ⟨(hP a0).1, (hP a0).2.1, (hP a0).2.2.1, hB H0 F ρ hG j Q hj hQ V hV,
        hcharTransformInt H0 F ρ hG j Q hQ V hV, fun a => ⟨hE H0 F ρ hG j Q hQ a.1 V hV, (hP a).2.2.2⟩⟩
    · intro x hx
      by_contra hfx
      have hxN : d⁻¹ * x ∈ N := by
        by_contra h'
        exact hfx ((hf x).2 h')
      have hxZ : x ∉ GaloisEigenclassElements p ρ := by
        have := hmiss (d⁻¹ * x) hxN
        simpa using this
      obtain ⟨σ, hσ, hσZ⟩ := hFAM H0 F ρ hG x hxZ
      exact hσZ (hx ⟨σ, hσ⟩)
  have hm := hQ N hN hNo d f hf
  rw [hzero] at hm
  unfold cosetMoment at hm
  rw [senOp_eq p ρ N Th hTh huTh, conjOp_eq p N d c hc huc] at hm
  have hind : ((N.index : ℂ_[p]))⁻¹ ≠ 0 := by
    have := AbsoluteGrothendieck.SecondMomentModules.index_ne_zero_of_isOpen₂ (F := F) N hNo
    exact inv_ne_zero (Nat.cast_ne_zero.mpr this)
  exact (mul_eq_zero.mp hm.symm).resolve_left hind

end
end AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem
