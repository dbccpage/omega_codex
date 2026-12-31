import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.PlaneForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.PlaneFormStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.LineForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.PairingSenOperatorDuality

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix
open AbsoluteGrothendieck.ConstantClassPlane hiding SrcAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.Dual
open AbsoluteGrothendieck.W71.Du (integralInversionRingHom inversion_map_zc integralInversion_th)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Du (basisBoundaryValueAtEveryPrime exists_basisBoundaryValue_ne_zero_atEveryPrime)

noncomputable section

theorem plane_duality_one_cusp_atEveryPrime (p : ℕ) [Fact p.Prime] : Ce.oneCuspPlaneFormAtEveryPrime p := by
  intro hA hD hBC hFun hCL _ hCuS _ X M z s H b ho g α β y hM hCu
  obtain ⟨Q⟩ := nonempty_markedChainData_atEveryPrime M.up hM
  obtain ⟨j, hj, -⟩ := ho.1
  have hj' : s.onP = j := funext fun f => (hj f).symm
  obtain ⟨θ, hθ⟩ : ∃ θ : padicIntMvPowerSeries p M.h →+* IteratedPowerSeries s.G.CC, θ = j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) := ⟨_, rfl⟩
  have hθ' : s.iwasawaToPlane = θ := funext fun f => by rw [hθ]; exact (hj _).symm
  have hth : ∀ a, θ (th p a) = ex (s.β a) (s.γ a) := by
    rw [← hθ']
    exact ho.2.1
  have hd : ∀ v, dP s.β s.γ s.δ v = v ⬝ᵥ (θ ∘ basisBoundaryValueAtEveryPrime M.up) := fun v =>
    Finset.sum_congr rfl fun r _ => by rw [Function.comp_apply, map_sub, map_one, hth]; rfl
  have hι : ∀ f, θ (integralInversionRingHom f) = io2 (θ f) := fun f => by
    rw [hθ, RingHom.comp_apply, RingHom.comp_apply, ← inversion_map_zc, ← hj']
    exact ho.2.2.2.1 _
  let uP : Gen g 1 → (IteratedPowerSeries s.G.CC)ˣ := fun t => Units.map (θ : padicIntMvPowerSeries p M.h →* IteratedPowerSeries s.G.CC) (Q.u0 t)
  have huP : ∀ t, θ (Q.u0 t) = uP t := fun _ => rfl
  have th0 : th p (0 : M.B) = 1 := (BinomialCharacter.binomialCharacterProperties_holds p M.h).2.1
  obtain ⟨t0, ht0⟩ : ∃ t, M.up.ab (Q.s t) ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨r, hr⟩ := exists_basisBoundaryValue_ne_zero_atEveryPrime M.up s.pair
    have e : bd Q.u0 = 0 := funext fun t => by rw [bd, Q.hu, hn, th0, sub_self, Pi.zero_apply]
    have e1 := congrArg (Q.N *ᵥ ·) Q.hφ
    simp only [mulVec_mulVec, Q.hN, one_mulVec, e, mulVec_zero] at e1
    exact hr (congrFun e1 r)
  have hr : ∃ r0, θ (basisBoundaryValueAtEveryPrime M.up r0) ≠ 0 := by
    by_contra h
    have h0 : θ ∘ basisBoundaryValueAtEveryPrime M.up = 0 := funext fun r => not_not.1 fun hr => h ⟨r, hr⟩
    have e := ringHom_comp_mulVec₂ θ (basisBoundaryValueAtEveryPrime M.up) Q.Dm
    rw [h0, mulVec_zero, Q.hφ] at e
    have e1 := congrFun e t0
    rw [Function.comp_apply, bd, Q.hu, map_sub, map_one, hth, Pi.zero_apply, sub_eq_zero] at e1
    have e2 := co_ex (s.β (M.up.ab (Q.s t0))) (s.γ (M.up.ab (Q.s t0))) 1 0
    rw [e1] at e2
    have e3 : s.β (M.up.ab (Q.s t0)) = 0 := by
      simpa [co, PowerSeries.coeff_one] using e2.symm
    obtain ⟨c, hc, hl⟩ := b.β_low
    have e4 := hl (M.up.ab (Q.s t0))
    rw [e3, norm_zero] at e4
    exact absurd e4 (not_le.2 (mul_pos hc (norm_pos_iff.2 ht0)))
  obtain ⟨r1, hr1⟩ := hr
  have hsx : ∀ c, Q.s (gx c) = y c := fun c => by rw [Q.hs]; rfl
  have hy := ((hCuS X M).2 g 1 α β y hM hCu).2.2.2.2.1
  have hcu : ∀ c, Q.u0 (gx c) = 1 := fun c => Units.ext (by
    rw [Q.hu, hsx, M.up.cap.2 _ (hy c)]
    exact th0)
  obtain ⟨la, hla⟩ := exists_linear_form_cusp_value Q.rel hcu Q.hN (fun h q => Q.ker _ (RingHom.id _) h q) t0
  have hq : bd Q.u0⁻¹ t0 = th p (-M.up.ab (Q.s t0)) - 1 := by rw [bd, ← Q.inv, Q.hu, integralInversion_th]
  have hDy : ∀ r, Q.Dm (gx 0) r = M.D (y 0) r := fun r => by rw [Q.hD, hsx]
  have hcone := fun k : Fin M.FreeModuleRank => exists_cycle_pairing_of_kills_cusps θ integralInversionRingHom io2 hι planeInvolution_planeInvolution huP
    (fun t => by rw [← huP, ← hι, Q.inv, ringHom_map_inv_units_apply θ huP]) Q.rel Q.hN Q.hρ (Q.ker _ θ) Q.hφ
    (bd Q.u0⁻¹ t0 • Pi.single k 1 - Q.Dm (gx 0) k • la) (fun c => by
      rw [Subsingleton.elim c 0]
      show Q.Dm (gx 0) ⬝ᵥ _ = 0
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, hla]
      simp only [smul_eq_mul]
      ring)
  choose η h1 h2 using hcone
  refine ⟨formMatrixInBasis Q.u0 Q.N integralInversionRingHom, fun v v' hv hv' => ?_,
    ⟨-M.up.ab (Q.s t0), la, η, neg_ne_zero.mpr ht0, ?_, fun k => ?_, fun v hv => ⟨v ⬝ᵥ (θ ∘ la), fun k => ?_⟩⟩,
    lineForm_properties_on_source_atEveryPrime hD hBC hCL hFun s ho hM hCu Q _ rfl⟩
  · rw [hd] at hv hv'
    exact planeForm_leibniz_atEveryPrime hA s ho hM hCu Q j hj' θ hθ r1 hr1 _ (by rw [hθ']) v v' hv hv'
  · have e := congrArg θ (hla.symm.trans (dotProduct_comm _ _))
    rw [hq, map_sub, map_one, hth, dotProduct, map_sum] at e
    rw [hθ', e]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, hDy]
  · rw [hd, hθ']
    exact h1 k
  · rw [hd] at hv
    have e := h2 k v hv
    have e1 : θ ∘ (bd Q.u0⁻¹ t0 • (Pi.single k 1 : Fin M.FreeModuleRank → padicIntMvPowerSeries p M.h) - Q.Dm (gx 0) k • la) =
        θ (bd Q.u0⁻¹ t0) • (Pi.single k 1 : Fin M.FreeModuleRank → IteratedPowerSeries s.G.CC) - θ (Q.Dm (gx 0) k) • (θ ∘ la) := by
      funext i
      simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, map_sub θ,
        map_mul θ, apply_ite θ, map_one θ, map_zero θ]
    rw [e1, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, hq, map_sub, map_one, hth, hDy,
      mul_one, smul_eq_mul, smul_eq_mul, mul_comm (θ (M.D (y 0) k))] at e
    rw [hθ']
    exact e

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
