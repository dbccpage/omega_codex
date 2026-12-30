import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Assembly
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.ClosedSurfaceAssembly
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem galois_surfaceSenTraceVanishing_of_intermediate_statements_atEveryPrime (hTop : AbsoluteGrothendieck.ScaledProcyclicMoments.FamilyVanishingWithoutRank p) (hPolynomialPresentation : AbsoluteGrothendieck.ScaledProcyclicMoments.ProPresentationAbelianisationHeisenberg p) (hTH : SurfaceSenOperatorExistsAtEveryPrime p)
    (hQEX : SurfaceMomentDistributionExistsAtEveryPrime p) (hINV : SurfaceMomentInvarianceAtEveryPrime p) (hcharTransformInt : SurfaceCharacterTransformIntegralAtEveryPrime p) (hB : SurfaceDistributionOrderBoundAtEveryPrime p)
    (hE : SurfaceCyclotomicEquivarianceAtEveryPrime p) (hPRO : SurfaceActionContinuousProPAtEveryPrime p) (hFAM : SurfaceFamilyHypothesesAtEveryPrime p) : GaloisSurfaceSenTraceVanishingAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e hL N hN hNo γ d Th c hTh hc hmiss
  obtain ⟨hfd, -, huTh, -, hC⟩ := hTH H0 F ρ hG N hN hNo
  refine ⟨hfd, ?_⟩
  obtain ⟨-, huc, -⟩ := hC d
  choose Qs hQs using hQEX H0 F ρ hG
  obtain ⟨f, hf⟩ := AbsoluteGrothendieck.SecondMomentModules.exists_locallyConstant_isInd_coset p N hNo d
  have hsch := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hG.2.2.1 hG.2.2.2.1
  have hzero : PolynomialMomentCombination p Qs γ f = 0 := by
    refine hTop F (NearIdentityGaloisElements p ρ) (fun a => ρ a.1) (fun a => cyclotomicCharPadicInt₃ p a.1) (PolynomialMomentCombination p Qs γ)
      (X * (X - 1) * γ).natDegree (fun a => (hPRO H0 F ρ hG a.1).1) hG.2.2.1 (fun a => a.2.1)
      (fun V hV => ?_)
      (fun g0 => inv_QF_of_forall p Qs γ _ fun i => hINV H0 F ρ hG i (Qs i) (hQs i) g0) f ?_
    · have hP := fun (a : NearIdentityGaloisElements p ρ) => hPolynomialPresentation F (ρ a.1) (hPRO H0 F ρ hG a.1).1
        ((hPRO H0 F ρ hG a.1).2 a.2) (fun V' hV' => Or.inl (hsch V' hV')) V hV
      have a0 : NearIdentityGaloisElements p ρ := ⟨1, AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem.one_mem_inertia_Iset p ρ⟩
      exact ⟨(hP a0).1, (hP a0).2.1, hB H0 F ρ hG Ph g gen pr ρt e hL Qs hQs γ V hV,
        hypI_QF_of_forall p V Qs γ fun i => hcharTransformInt H0 F ρ hG i (Qs i) (hQs i) V hV,
        fun a => ⟨hypE_QF_of_forall p _ _ V Qs γ fun i => hE H0 F ρ hG i (Qs i) (hQs i) a.1 V hV,
          (hP a).2.2⟩⟩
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
  rw [QF_apply_eq_sum_coeff] at hzero
  have hm : ∀ i, Qs i f = cosetMoment p ρ i N d := fun i => hQs i N hN hNo d f hf
  simp only [hm, cosetMoment] at hzero
  rw [AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem.senOp_eq p ρ N Th hTh huTh, AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem.conjOp_eq p N d c hc huc] at hzero
  have hsum : ∀ (s : Finset ℕ) (a t : ℕ → ℂ_[p]) (u : ℂ_[p]),
      ∑ i ∈ s, a i * (u * t i) = u * ∑ i ∈ s, a i * t i := by
    intro s a t u
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hsum, sum_coeff_mul_trace_pow_mul_eq_trace_aeval_mul] at hzero
  have hind : ((N.index : ℂ_[p]))⁻¹ ≠ 0 := by
    have := AbsoluteGrothendieck.SecondMomentModules.index_ne_zero_of_isOpen₂ (F := F) N hNo
    exact inv_ne_zero (Nat.cast_ne_zero.mpr this)
  have h2 := (mul_eq_zero.mp hzero).resolve_left hind
  have polarization_condition : aeval Th (X * (X - 1) * γ) = Th * (Th - 1) * aeval Th γ := by
    simp [map_mul, map_sub]
  rwa [polarization_condition] at h2

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.ClosedSurfaceAssembly
