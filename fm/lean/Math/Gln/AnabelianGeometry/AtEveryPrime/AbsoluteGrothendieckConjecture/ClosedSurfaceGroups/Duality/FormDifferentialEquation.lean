import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.FormDifferentialEquation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.ChainLifts

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.W71.EigensectionDuality₂ AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup PowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem form_equation_on_eigensections_atEveryPrime (hDA : DualityThetaCompatibilityAtEveryPrime p) (hEx : MarkedGroupDataExistAtEveryPrime p) (hO : RestrictionToSigmaRingHom p) (hFun : FunAuxiliaryStatement p)
    (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) (hB : ProPSurfaceGroupDuality.BaseStatement)
    {Xc : CtxAtEveryPrime p} {M : ModAtEveryPrime Xc} (z : PtAtEveryPrime M) {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V)
    (s : ProPSurfaceGroupDuality.Gen g n → Xc.F) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ) (hM : MarkSys p α β y)
    (hCu : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf Xc.x M.V y)
    (hs : s = Sum.elim (fun i => (α i : Xc.F)) (Sum.elim (fun i => (β i : Xc.F)) fun c => (y c : Xc.F)))
    (hu : ∀ t, u t = AbsoluteGrothendieck.L0.expSeriesUnit (z.β (M.ab (s t)))) (r0 : Fin M.R) (hr0 : es (z.β (M.ab (M.b r0))) - 1 ≠ 0) :
    ∃ N : Fin M.R → ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p M.h,
      (∀ i r, ∑ t, N i t * M.D (s t) r = if i = r then 1 else 0) ∧
      (∀ t, (u t : PowerSeries z.G.CC) - 1 =
        ∑ r, iwasawaRestrictToSigmaAtEveryPrime z (M.D (s t) r) * (es (z.β (M.ab (M.b r))) - 1)) ∧
      ∀ (w w' : Fin M.R → PowerSeries z.G.CC) (x x' : z.G.CC), ThetaConnection z.T w = (1 + C x * X) • w →
        ThetaConnection z.T w' = (1 + C x' * X) • w' → dd z.β (fun r => M.ab (M.b r)) w = 0 →
        dd z.β (fun r => M.ab (M.b r)) w' = 0 →
        X * derivative (R := z.G.CC) (ProPSurfaceGroupDuality.bf u (baseChangeSectionLift (iwasawaRestrictToSigmaAtEveryPrime z) N w)
          ((rescale (-1 : z.G.CC)) ∘ baseChangeSectionLift (iwasawaRestrictToSigmaAtEveryPrime z) N w')) = (1 + C (x - x') * X) *
          ProPSurfaceGroupDuality.bf u (baseChangeSectionLift (iwasawaRestrictToSigmaAtEveryPrime z) N w) ((rescale (-1 : z.G.CC)) ∘ baseChangeSectionLift (iwasawaRestrictToSigmaAtEveryPrime z) N w') := by
  classical
  obtain ⟨ψ, hψv, hrel, -, -, N, e, Φ, hN, -⟩ := Up.W71.Du.exists_foxMatrix_generators_splitting_atEveryPrime hL hF hC M α β y hM
  have hst : ∀ t, s t = ((Sum.elim α (Sum.elim β y) t : M.V) : Xc.F) := by
    intro t; rw [hs]; rcases t with i | i | i <;> rfl
  have hN' : ∀ i r, ∑ t, N i t * M.D (s t) r = if i = r then 1 else 0 := fun i r => by
    simpa only [hst] using hN i r
  obtain ⟨-, act, c, up, U, hP, hX, hBa, hcz, -⟩ := ((hEx.2.2.2 Xc).2.2 M).2.2.2.2 z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, PtAtEveryPrime.β, hcz]
  obtain ⟨⟨j, hj, -⟩, hinv, -, hE⟩ := hO M.d M.e c up z.G.CC z.G.io z.G.θ
  rw [eβ] at hj hinv hE
  obtain ⟨H0, H1, n1, c', hGal, hSen⟩ := hBa.2
  obtain ⟨t0, u0, hLg⟩ := hSen.2.2.2.2.1
  have hE' := (hE act t0 u0 hBa.1 hLg).2.2
  set mA : padicIntMvPowerSeries p M.h →+* padicComplexPowerSeries p M.h := MvPowerSeries.map (GaussFieldAbelConverse.zc p) with hmA
  have hjZ : ∀ f, j (mA f) = iwasawaRestrictToSigmaAtEveryPrime z f := fun f => by rw [hj, iwasawaRestrictToSigma_apply_atEveryPrime]; rfl
  have hjc : j.comp mA = iwasawaRestrictToSigmaAtEveryPrime z := RingHom.ext hjZ
  have hdZ := AbsoluteGrothendieck.W71.Ch.dZ_foxDerivative_eq_th_sub_one M.ex.2.1 hP.2.2.1 hX.1 hX.2.1 hX.2.2.2.1
  let uZ : ProPSurfaceGroupDuality.Gen g n → (padicIntMvPowerSeries p M.h)ˣ := ψ ∘ Sum.elim α (Sum.elim β y)
  have huZ : ∀ t, (uZ t : padicIntMvPowerSeries p M.h) = th p (M.ab (s t)) := fun t => by rw [hst]; exact hψv _
  let eZ : Fin M.R → padicIntMvPowerSeries p M.h := fun r => th p (M.ab (M.b r)) - 1
  have hdz : ∀ t, (uZ t : padicIntMvPowerSeries p M.h) - 1 = ∑ r, M.D (s t) r * eZ r := fun t => by
    rw [huZ, hst, ← hdZ]; rfl
  let uA : ProPSurfaceGroupDuality.Gen g n → (padicComplexPowerSeries p M.h)ˣ := fun t => Units.map mA.toMonoidHom (uZ t)
  have huA : ∀ t, (uA t : padicComplexPowerSeries p M.h) = mA (th p (M.ab (s t))) := fun t => by
    show mA (uZ t) = _
    rw [huZ]
  have hrelA : ProPSurfaceGroupDuality.surfaceRelator₄ uA = 1 := by
    rw [show uA = (Units.map mA.toMonoidHom) ∘ uZ from rfl, AbsoluteGrothendieck.W71.Du.map_relG, hrel, map_one]
  have hju : ∀ t, j (uA t) = u t := fun t => by
    rw [huA, hjZ, iwasawaRestrictToSigma_groupLike_atEveryPrime hFun, hu]; rfl
  have huS : ∀ t, (u t : PowerSeries z.G.CC) = iwasawaRestrictToSigmaAtEveryPrime z (uZ t) := fun t => by
    rw [← hju t]; exact hjZ _
  have hBA := (hB.1 (padicComplexPowerSeries p M.h) (PowerSeries z.G.CC) j g n uA u hrelA hju).2.2
  have hd : ∀ t, (u t : PowerSeries z.G.CC) - 1 =
      ∑ r, iwasawaRestrictToSigmaAtEveryPrime z (M.D (s t) r) * (es (z.β (M.ab (M.b r))) - 1) := fun t => by
    rw [huS, ← map_one (iwasawaRestrictToSigmaAtEveryPrime z), ← map_sub, hdz, map_sum]
    simp only [map_mul, eZ, map_sub, map_one, iwasawaRestrictToSigma_groupLike_atEveryPrime hFun]
  let vK : Fin M.R → Fin M.R → padicComplexPowerSeries p M.h := fun l => mA (eZ r0) • Pi.single l 1 - mA (eZ l) • Pi.single r0 1
  let ET : (Fin M.R → padicComplexPowerSeries p M.h) → Fin M.R → padicComplexPowerSeries p M.h :=
    fun v r => senDerivation₂ p M.d M.e c t0 (v r) + M.T.mulVec v r
  have hcyc : ∀ l, ProPSurfaceGroupDuality.bd uA ⬝ᵥ baseChangeSectionLift mA N (vK l) = 0 := fun l => by
    rw [bd_dotProduct_sectionLift mA hN' uZ eZ hdz uA (fun t => rfl)]
    simp only [vK, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hji : ∀ f, j (groupInversionSubst p f) = rescale (-1 : z.G.CC) (j f) := fun f => by rw [hj, hinv, hj]
  have hjI : ∀ a : ProPSurfaceGroupDuality.Gen g n → padicComplexPowerSeries p M.h, j ∘ (groupInversionSubst p ∘ a) = (rescale (-1 : z.G.CC)) ∘ (j ∘ a) :=
    fun a => funext fun t => hji (a t)
  have hjET : ∀ v, j ∘ ET v = ThetaConnection z.T (j ∘ v) := fun v => by
    funext r
    simp only [Function.comp_apply, ET, map_add, ThetaConnection]
    rw [hj (senDerivation₂ p M.d M.e c t0 (v r)), hE', ← hj]
    congr 1
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = (M.T.map (onS z.G.io z.β)) r i * _
    rw [Matrix.map_apply, hj]
  have hjL : ∀ v, j ∘ baseChangeSectionLift mA N v = baseChangeSectionLift (iwasawaRestrictToSigmaAtEveryPrime z) N (j ∘ v) := fun v => by
    rw [comp_sectionLift, hjc]
  have hQ : ∀ l l', thetaDefect (fun v v' => ProPSurfaceGroupDuality.bf u (baseChangeSectionLift (iwasawaRestrictToSigmaAtEveryPrime z) N v)
      ((rescale (-1 : z.G.CC)) ∘ baseChangeSectionLift (iwasawaRestrictToSigmaAtEveryPrime z) N v')) (ThetaConnection z.T) (j ∘ vK l) (j ∘ vK l') = 0 := by
    intro l l'
    have h1 := hDA Xc M act c up U hP hX hBa t0 u0 hLg g n α β y s uA hM hCu hs huA (vK l) (vK l')
      (baseChangeSectionLift mA N (vK l)) (baseChangeSectionLift mA N (vK l')) (baseChangeSectionLift mA N (ET (vK l))) (baseChangeSectionLift mA N (ET (vK l')))
      (hcyc l) (hcyc l') (fun r => (sum_baseChangeSectionLift_mul mA hN' (vK l) r).symm) (fun r => (sum_baseChangeSectionLift_mul mA hN' (vK l') r).symm)
      (fun r => (sum_baseChangeSectionLift_mul mA hN' (ET (vK l)) r).symm) (fun r => (sum_baseChangeSectionLift_mul mA hN' (ET (vK l')) r).symm)
    have h2 := congrArg j h1
    rw [map_add, map_add, hj (senDerivation₂ p M.d M.e c t0 _), hE', ← hj] at h2
    simp only [← chainForm_bf_comp_eq_map uA j u hBA, hjI, hjL, hjET] at h2
    simp only [thetaDefect]
    rw [h2]
    ring
  have hK : ∀ l, j ∘ vK l = (es (z.β (M.ab (M.b r0))) - 1) • (Pi.single l 1 : Fin M.R → PowerSeries z.G.CC) -
      (es (z.β (M.ab (M.b l))) - 1) • Pi.single r0 1 := fun l => by
    funext i
    simp only [vK, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, map_sub j,
      map_mul j, hjZ, apply_ite j, map_one j, map_zero j]
    simp only [eZ, map_sub, map_one, iwasawaRestrictToSigma_groupLike_atEveryPrime hFun]
  simp only [hK] at hQ
  exact ⟨N, hN', hd, fun w w' x x' hw hw' hdw hdw' =>
    eigensection_form_ode_on_cycles (iwasawaRestrictToSigmaAtEveryPrime z) N u z.T (fun l => es (z.β (M.ab (M.b l))) - 1) r0 hr0 hQ w w' x x' hw hw' hdw hdw'⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
