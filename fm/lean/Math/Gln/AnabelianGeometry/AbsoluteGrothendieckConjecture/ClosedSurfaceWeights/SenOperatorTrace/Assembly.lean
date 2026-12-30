import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.ConditionalTheorem

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem inPadicInt_sub {a b : ℂ_[p]} (ha : InPadicInt p a) (hb : InPadicInt p b) : InPadicInt p (a - b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x - y, by simp⟩

theorem gt_sub_I {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (Q R : Dist p F)
    (hQ : HasIntegralCharacterTransform p Q V) (hR : HasIntegralCharacterTransform p R V) : HasIntegralCharacterTransform p (Q - R) V := by
  intro ψ hψ
  rw [LinearMap.sub_apply, mul_sub]
  exact inPadicInt_sub p (hQ ψ hψ) (hR ψ hψ)

theorem gt_sub_E {F : Type} [Group F] [TopologicalSpace F] (φ : MulAut F) (χ : ℤ_[p])
    (V : Subgroup F) (Q R : Dist p F) (hQ : IsCharacterEquivariant p φ χ Q V) (hR : IsCharacterEquivariant p φ χ R V) :
    IsCharacterEquivariant p φ χ (Q - R) V := by
  intro i n b ψ ψ' hk hψ hψn hb hbχ hψ'
  rw [LinearMap.sub_apply, LinearMap.sub_apply, hQ i n b ψ ψ' hk hψ hψn hb hbχ hψ',
    hR i n b ψ ψ' hk hψ hψn hb hbχ hψ']

theorem gt_sub_inv {F : Type} [TopologicalSpace F] (Q R : Dist p F) (T : F → F)
    (hQ : Inv p Q T) (hR : Inv p R T) : Inv p (Q - R) T := by
  intro f g hfg
  rw [LinearMap.sub_apply, LinearMap.sub_apply, hQ f g hfg, hR f g hfg]

theorem galois_senOperatorTraceEqOne_of_firstMomentSubHaarOrderOne (hHaar : existsHaarDistribution p) (hBT : firstMomentSubHaarOrderOne p) : GaloisSenOperatorTraceEqOne p := by
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e hL N hN hNo d Th c hTh hc hmiss
  have hTH := AbsoluteGrothendieck.SenOperatorClosedSurface.Final.surfaceSenOperatorExists_holds p
  obtain ⟨-, -, huTh, -, hC⟩ := hTH H0 F ρ hG N hN hNo
  obtain ⟨-, huc, -⟩ := hC d
  obtain ⟨Q₁, hQ₁⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments.momentDistributionExists_of_senOperator p hTH H0 F ρ hG 1
  obtain ⟨Ha, hHa, hHinv, hHIE⟩ := hHaar H0 F ρ hG
  obtain ⟨f, hf⟩ := AbsoluteGrothendieck.SecondMomentModules.exists_locallyConstant_isInd_coset p N hNo d
  have hsch := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hG.2.2.1 hG.2.2.2.1
  have hPRO := AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms.pro_main p
  have hzero : (Q₁ - Ha) f = 0 := by
    refine AbsoluteGrothendieck.ScaledProcyclicMoments.familyVanishingWithoutRank_holds p F (NearIdentityGaloisElements p ρ) (fun a => ρ a.1) (fun a => cyclotomicCharPadicInt₃ p a.1) (Q₁ - Ha) 1
      (fun a => (hPRO H0 F ρ hG a.1).1) hG.2.2.1 (fun a => a.2.1) (fun V hV => ?_)
      (fun g0 => gt_sub_inv p Q₁ Ha _ (AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments.inv_main p hTH H0 F ρ hG 1 Q₁ hQ₁ g0)
        (hHinv g0)) f ?_
    · have hP := fun (a : NearIdentityGaloisElements p ρ) => AbsoluteGrothendieck.ScaledProcyclicMoments.proPresentationAbelianHeisenberg_holds p F (ρ a.1) (hPRO H0 F ρ hG a.1).1
        ((hPRO H0 F ρ hG a.1).2 a.2) (fun V' hV' => Or.inl (hsch V' hV')) V hV
      have a0 : NearIdentityGaloisElements p ρ := ⟨1, AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem.one_mem_inertia_Iset p ρ⟩
      exact ⟨(hP a0).1, (hP a0).2.1, hBT H0 F ρ hG Ph g gen pr ρt e hL Q₁ Ha hQ₁ hHa V hV,
        gt_sub_I p V Q₁ Ha (AbsoluteGrothendieck.SenOperatorClosedSurface.Final.surfaceCharacterTransformIntegral_holds p H0 F ρ hG 1 Q₁ hQ₁ V hV) (hHIE V hV).1,
        fun a => ⟨gt_sub_E p _ _ V Q₁ Ha (AbsoluteGrothendieck.SenOperatorClosedSurface.Final.surfaceCyclotomicEquivariance_holds p H0 F ρ hG 1 Q₁ hQ₁ a.1 V hV)
          ((hHIE V hV).2 a.1), (hP a).2.2⟩⟩
    · intro x hx
      by_contra hfx
      have hxN : d⁻¹ * x ∈ N := by
        by_contra h'
        exact hfx ((hf x).2 h')
      have hxZ : x ∉ GaloisEigenclassElements p ρ := by
        have := hmiss (d⁻¹ * x) hxN
        simpa using this
      obtain ⟨σ, hσ, hσZ⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.Final.surfaceFamilyHypotheses_holds p H0 F ρ hG x hxZ
      exact hσZ (hx ⟨σ, hσ⟩)
  rw [LinearMap.sub_apply, sub_eq_zero, hQ₁ N hN hNo d f hf, hHa N hN hNo d f hf] at hzero
  unfold cosetMoment at hzero
  rw [pow_one, AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem.senOp_eq p ρ N Th hTh huTh, AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem.conjOp_eq p N d c hc huc]
    at hzero
  have hind : ((N.index : ℂ_[p]))⁻¹ ≠ 0 := by
    have := AbsoluteGrothendieck.SecondMomentModules.index_ne_zero_of_isOpen₂ (F := F) N hNo
    exact inv_ne_zero (Nat.cast_ne_zero.mpr this)
  exact mul_left_cancel₀ hind (hzero.trans (mul_one _).symm)

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
