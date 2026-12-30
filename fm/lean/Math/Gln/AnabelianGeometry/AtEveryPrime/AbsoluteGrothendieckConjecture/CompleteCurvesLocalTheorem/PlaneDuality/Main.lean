import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneDuality.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspDefs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneDuality.MarkedSystemChains

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Du
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix
open AbsoluteGrothendieck.ConstantClassPlane hiding SrcAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.Dual
open AbsoluteGrothendieck.W71.Du (integralInversionRingHom inversion_map_zc integralInversion_th integralInversion_involutive)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Du (basisAugmentationAtEveryPrime)

noncomputable section

theorem plane_form_of_dualityThetaCompatibility_atEveryPrime (p : ℕ) [Fact p.Prime] (hA : ClosedSurfaceClasses.Up.L0.DualityThetaCompatibilityAtEveryPrime p) : OneCuspConstantClasses.Form_Cut_atEveryPrime p := by
  intro X M z s H b ho g α β y hK
  obtain ⟨Q0⟩ := nonempty_markedSystemChainData_atEveryPrime M.up hK.mark
  obtain ⟨e, he⟩ := hK.bas
  let ε : Fin M.FreeModuleRank₂ → Gen g 1 := fun r => Sum.elim ga gb (e r)
  have hinj : Function.Injective ε := fun r r' h => e.injective (by
    have h' : (Sum.elim ga gb (e r) : Gen g 1) = Sum.elim ga gb (e r') := h
    rcases hr : e r with i | i <;> rcases hr' : e r' with i' | i' <;> rw [hr, hr'] at h' <;> simp at h' ⊢ <;> exact h')
  have hsum : ∀ f : Gen g 1 → padicIntMvPowerSeries p M.h, ∑ t, f t = ∑ r, f (ε r) + f (gx 0) := fun f => by
    rw [e.sum_comp fun t => f (Sum.elim ga gb t)]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, add_assoc]
  have hD : ∀ r, Q0.Dm (ε r) = Pi.single r 1 := fun r => by
    have e1 : Q0.s (ε r) = M.up.b r := by
      rw [Q0.hs, he]
      show Sum.elim _ _ (Sum.elim ga gb (e r)) = _
      rcases e r with i | i <;> rfl
    exact (funext fun k => by rw [Q0.hD, e1]).trans (s.fox.2.1 r)
  let Q : MarkedSystemChainDataAtEveryPrime M.up α β y := { Q0 with
    N := generatorChainMatrix _ ε
    hN := by
      ext1 r k
      rw [generatorChainMatrix_mul_apply, hD, one_apply, Pi.single_apply]
      exact if_congr eq_comm rfl rfl }
  obtain ⟨j, hj, -⟩ := ho.1
  have hj' : s.onP = j := funext fun f => (hj f).symm
  obtain ⟨θ, hθ⟩ : ∃ θ : padicIntMvPowerSeries p M.h →+* IteratedPowerSeries s.G.CC, θ = j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) := ⟨_, rfl⟩
  have hθ' : s.iwasawaToPlane = θ := funext fun f => by rw [hθ]; exact (hj _).symm
  have hth : ∀ a, θ (th p a) = ex (s.β a) (s.γ a) := by
    rw [← hθ']
    exact ho.2.1
  have hd : ∀ v, dP s.β s.γ s.δ v = v ⬝ᵥ (θ ∘ basisAugmentationAtEveryPrime M.up) := fun v =>
    Finset.sum_congr rfl fun r _ => by rw [Function.comp_apply, map_sub, map_one, hth]; rfl
  have hι : ∀ f, θ (integralInversionRingHom f) = io2 (θ f) := fun f => by
    rw [hθ, RingHom.comp_apply, RingHom.comp_apply, ← inversion_map_zc, ← hj']
    exact ho.2.2.2.1 _
  have hsx : ∀ c, Q0.s (gx c) = y c := fun c => by rw [Q0.hs]; rfl
  have hcu : ∀ c, Q0.u0 (gx c) = 1 := fun c => Units.ext (by
    rw [Subsingleton.elim c 0, Q0.hu, hsx, M.up.cap.2 _ hK.rad]
    exact (BinomialCharacter.binomialCharacterProperties_holds p M.h).2.1)
  have hcP : OneCuspConstantClasses.cuPAtEveryPrime s (y 0) = θ ∘ Q0.Dm (gx 0) := funext fun r => by
    rw [Function.comp_apply, Q0.hD, hsx, ← hθ']
    rfl
  obtain ⟨r1, hr1⟩ := exists_phi_ne_zero_on_plane_atEveryPrime s b θ hth
  obtain ⟨C, hC⟩ := exists_formMatrix_mul_eq_one hinj hsum Q0.rel hcu (fun r => by
    show jd Q0.u0 (Sum.elim ga gb (e r)) = 1
    rcases e r with i | i <;> rfl) integralInversionRingHom
  obtain ⟨c, ci, hc, hφ⟩ := pairing_cuspVector_eq_unit_smul_boundary hsum Q0.rel hcu integralInversionRingHom Q0.inv hD Q0.hρ Q0.hφ
  have hP : ∀ B w w', bP (K := s.G.CC) (R := M.FreeModuleRank₂) B w w' = w ⬝ᵥ (B *ᵥ (io2 ∘ w')) := fun _ _ _ => rfl
  have hsk : ∀ v v', v ⬝ᵥ (θ ∘ basisAugmentationAtEveryPrime M.up) = 0 → bP ((formMatrixInBasis Q0.u0 (generatorChainMatrix _ ε) integralInversionRingHom).map θ) v v' =
      -io2 (bP ((formMatrixInBasis Q0.u0 (generatorChainMatrix _ ε) integralInversionRingHom).map θ) v' v) := fun v v' hv => by
    rw [hP, hP]
    exact form_antiHermitian_on_cycles θ integralInversionRingHom io2 hι planeInvolution_planeInvolution Q0.rel Q0.inv Q.hN Q0.hφ v v' hv
  refine ⟨formMatrixInBasis Q0.u0 (generatorChainMatrix _ ε) integralInversionRingHom, fun v v' hv hv' => ?_, fun q => ?_⟩
  · rw [hd] at hv hv'
    rw [hθ']
    refine ⟨⟨hsk v v' hv, ?_⟩, ?_⟩
    · have e1 : Q0.Dm (gx 0) ᵥ* formMatrixInBasis Q0.u0 (generatorChainMatrix _ ε) integralInversionRingHom = -ci • (integralInversionRingHom ∘ basisAugmentationAtEveryPrime M.up) := by
        rw [hφ, smul_smul, neg_mul_neg, mul_comm, hc, one_smul]
      have e2 : θ ∘ (-ci • (integralInversionRingHom ∘ basisAugmentationAtEveryPrime M.up)) = θ (-ci) • (io2 ∘ (θ ∘ basisAugmentationAtEveryPrime M.up)) := funext fun r => by
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul θ, hι]
      rw [hsk _ _ hv, hP, hcP, dotProduct_mulVec, ← ringHom_comp_vecMul₂, e1, e2, smul_dotProduct, ringHom_comp_dotProduct,
        dotProduct_comm, hv, map_zero, smul_zero, map_zero, neg_zero]
    · rw [bP_ThP_Tc_eq_bP_ThP_T_atEveryPrime s ho]
      exact bP_leibniz_ThP_on_cycles_atEveryPrime hA s ho hK.mark hK.cusp Q j hj' θ hθ r1 hr1 _ rfl v v' hv hv'
  · obtain ⟨a, ha⟩ := koszul_cycles_pairing_eq_wedge_coordinates hC integralInversionRingHom integralInversion_involutive hc hφ q.divNat q.modNat
    refine ⟨a, fun v _ => ?_⟩
    have e1 := congrArg (θ ∘ ·) ha
    simp only [ringHom_comp_mulVec₂] at e1
    have e2 : ∀ w : Fin M.FreeModuleRank₂ → padicIntMvPowerSeries p M.h, θ ∘ (integralInversionRingHom ∘ w) = io2 ∘ fun r => θ (w r) :=
      fun w => funext fun r => hι _
    rw [e2] at e1
    rw [hθ', hP, hcP]
    refine (congrArg (v ⬝ᵥ ·) e1).trans ?_
    simp only [dotProduct, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, map_sub,
      map_mul θ, apply_ite θ, map_one, map_zero, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, LagrangianKernel.wg]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Du
