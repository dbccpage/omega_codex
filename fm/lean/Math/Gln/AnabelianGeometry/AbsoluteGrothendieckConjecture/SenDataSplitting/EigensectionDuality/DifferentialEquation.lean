import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionDuality.FormOnChains
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionDuality.LiftsChangeOfRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Lifts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointMapFoxDerivatives

namespace AbsoluteGrothendieck.W71.EigensectionDuality₂
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rescale_neg_one_ne_zero {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {f : PowerSeries CC} (hf : f ≠ 0) :
    rescale (-1 : CC) f ≠ 0 := by
  intro h0
  apply hf
  ext k
  have h1 := congrArg (coeff k) h0
  rw [coeff_rescale, map_zero] at h1
  rw [map_zero]
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem eigensection_form_ode_on_cycles {CC Z : Type} [NontriviallyNormedField CC] [CharZero CC] [CommRing Z] {g n R : ℕ}
    (θ : Z →+* PowerSeries CC) (N : Fin R → ProPSurfaceGroupDuality.Gen g n → Z) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries CC)ˣ)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (d : Fin R → PowerSeries CC) (r0 : Fin R) (hr0 : d r0 ≠ 0)
    (hQ : ∀ l l', thetaDefect (fun v v' => ProPSurfaceGroupDuality.bf u (baseChangeSectionLift θ N v) ((rescale (-1 : CC)) ∘ baseChangeSectionLift θ N v')) (ThetaConnection T)
      (d r0 • (Pi.single l 1 : Fin R → PowerSeries CC) - d l • Pi.single r0 1)
      (d r0 • (Pi.single l' 1 : Fin R → PowerSeries CC) - d l' • Pi.single r0 1) = 0)
    (w w' : Fin R → PowerSeries CC) (x x' : CC) (hw : ThetaConnection T w = (1 + C x * X) • w)
    (hw' : ThetaConnection T w' = (1 + C x' * X) • w') (hd : ∑ l, w l * d l = 0) (hd' : ∑ l, w' l * d l = 0) :
    X * derivative (R := CC) (ProPSurfaceGroupDuality.bf u (baseChangeSectionLift θ N w) ((rescale (-1 : CC)) ∘ baseChangeSectionLift θ N w')) =
      (1 + C (x - x') * X) * ProPSurfaceGroupDuality.bf u (baseChangeSectionLift θ N w) ((rescale (-1 : CC)) ∘ baseChangeSectionLift θ N w') := by
  have la : ∀ v v', baseChangeSectionLift θ N (v + v') = baseChangeSectionLift θ N v + baseChangeSectionLift θ N v' := fun v v' => by
    funext t; simp [baseChangeSectionLift, add_mul, Finset.sum_add_distrib]
  have ls : ∀ (a : PowerSeries CC) v, baseChangeSectionLift θ N (a • v) = a • baseChangeSectionLift θ N v := fun a v => by
    funext t; simp [baseChangeSectionLift, Finset.mul_sum, mul_assoc]
  have ia : ∀ a b : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC, (rescale (-1 : CC)) ∘ (a + b) =
      (rescale (-1 : CC)) ∘ a + (rescale (-1 : CC)) ∘ b := fun a b => by funext t; simp
  have is : ∀ (a : PowerSeries CC) (b : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC), (rescale (-1 : CC)) ∘ (a • b) =
      rescale (-1 : CC) a • ((rescale (-1 : CC)) ∘ b) := fun a b => by funext t; simp
  let F : (Fin R → PowerSeries CC) → (Fin R → PowerSeries CC) → PowerSeries CC :=
    fun v v' => ProPSurfaceGroupDuality.bf u (baseChangeSectionLift θ N v) ((rescale (-1 : CC)) ∘ baseChangeSectionLift θ N v')
  have hA1 : ∀ v1 v2 v', F (v1 + v2) v' = F v1 v' + F v2 v' := fun _ _ _ => by simp only [F, la, chainForm_bf_add_left]
  have hA2 : ∀ v v1 v2, F v (v1 + v2) = F v v1 + F v v2 := fun _ _ _ => by simp only [F, la, ia, chainForm_bf_add_right]
  have hS1 : ∀ (a : PowerSeries CC) v v', F (a • v) v' = a * F v v' := fun _ _ _ => by
    simp only [F, ls, chainForm_bf_smul_left]
  have hS2 : ∀ (a : PowerSeries CC) v v', F v (a • v') = rescale (-1 : CC) a * F v v' := fun _ _ _ => by
    simp only [F, ls, is, chainForm_bf_smul_right]
  have hT1 := Ch.thetaOperator_add T
  have hT2 : ∀ (a : PowerSeries CC) v, ThetaConnection T (a • v) = (X * derivative (R := CC) a) • v + a • ThetaConnection T v := fun a v =>
    funext fun i => Ch.thetaOperator_smul₂ T a v i
  have h1 := thetaDefect_sum_smul_eq_zero F (ThetaConnection T) hA1 hA2 hS1 hS2 hT1 hT2 _ hQ w w'
  rw [sum_smul_koszul_single, sum_smul_koszul_single, hd, hd', zero_smul, sub_zero, sub_zero, Q_smul1 F (ThetaConnection T) hA1 hA2 hS1 hS2 hT1 hT2,
    Q_smul2 F (ThetaConnection T) hA1 hA2 hS1 hS2 hT1 hT2] at h1
  exact ode_of_thetaDefect_eq_zero F (ThetaConnection T) hS1 hS2 hw hw'
    ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hr0)).resolve_left (rescale_neg_one_ne_zero hr0))

theorem eigensectionForm_differential_equation (hDA : DualityThetaCompatibility p) (hEx : GenusZeroDataExist p) (hO : RestrictionToSigmaRingHom p) (hFun : FunAuxiliaryStatement p)
    (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) (hB : ProPSurfaceGroupDuality.BaseStatement)
    {Xc : Ctx p} {M : Mod Xc} (z : Pt M) {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V)
    (s : ProPSurfaceGroupDuality.Gen g n → Xc.F) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ) (hM : MarkSys p α β y)
    (hCu : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf Xc.x M.V y)
    (hs : s = Sum.elim (fun i => (α i : Xc.F)) (Sum.elim (fun i => (β i : Xc.F)) fun c => (y c : Xc.F)))
    (hu : ∀ t, u t = expSeriesUnit (z.β (M.ab (s t)))) (r0 : Fin M.R) (hr0 : es (z.β (M.ab (M.b r0))) - 1 ≠ 0) :
    ∃ N : Fin M.R → ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p M.h,
      (∀ i r, ∑ t, N i t * M.D (s t) r = if i = r then 1 else 0) ∧
      (∀ t, (u t : PowerSeries z.G.CC) - 1 =
        ∑ r, Du.restrictToSigmaHom z (M.D (s t) r) * (es (z.β (M.ab (M.b r))) - 1)) ∧
      ∀ (w w' : Fin M.R → PowerSeries z.G.CC) (x x' : z.G.CC), ThetaConnection z.T w = (1 + C x * X) • w →
        ThetaConnection z.T w' = (1 + C x' * X) • w' → dd z.β (fun r => M.ab (M.b r)) w = 0 →
        dd z.β (fun r => M.ab (M.b r)) w' = 0 →
        X * derivative (R := z.G.CC) (ProPSurfaceGroupDuality.bf u (baseChangeSectionLift (Du.restrictToSigmaHom z) N w)
          ((rescale (-1 : z.G.CC)) ∘ baseChangeSectionLift (Du.restrictToSigmaHom z) N w')) = (1 + C (x - x') * X) *
          ProPSurfaceGroupDuality.bf u (baseChangeSectionLift (Du.restrictToSigmaHom z) N w) ((rescale (-1 : z.G.CC)) ∘ baseChangeSectionLift (Du.restrictToSigmaHom z) N w') := by
  classical
  obtain ⟨ψ, hψv, hrel, -, -, N, e, Φ, hN, -⟩ := Du.exists_foxMatrix_section hL hF hC M α β y hM
  have hst : ∀ t, s t = ((Sum.elim α (Sum.elim β y) t : M.V) : Xc.F) := by
    intro t; rw [hs]; rcases t with i | i | i <;> rfl
  have hN' : ∀ i r, ∑ t, N i t * M.D (s t) r = if i = r then 1 else 0 := fun i r => by
    simpa only [hst] using hN i r
  obtain ⟨-, act, c, up, U, hP, hX, hBa, hcz, -⟩ := ((hEx.2.2.2 Xc).2.2 M).2.2.2.2 z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, Pt.β, hcz]
  obtain ⟨⟨j, hj, -⟩, hinv, -, hE⟩ := hO M.d M.e c up z.G.CC z.G.io z.G.θ
  rw [eβ] at hj hinv hE
  obtain ⟨H0, H1, n1, c', hGal, hSen⟩ := hBa.2
  obtain ⟨t0, u0, hLg⟩ := hSen.2.2.2.2.1
  have hE' := (hE act t0 u0 hBa.1 hLg).2.2
  set mA : padicIntMvPowerSeries p M.h →+* padicComplexPowerSeries p M.h := MvPowerSeries.map (GaussFieldAbelConverse.zc p) with hmA
  have hjZ : ∀ f, j (mA f) = Du.restrictToSigmaHom z f := fun f => by rw [hj, Du.restrictToSigmaHom_apply]; rfl
  have hjc : j.comp mA = Du.restrictToSigmaHom z := RingHom.ext hjZ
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
    rw [show uA = (Units.map mA.toMonoidHom) ∘ uZ from rfl, Du.map_relG, hrel, map_one]
  have hju : ∀ t, j (uA t) = u t := fun t => by
    rw [huA, hjZ, Du.restrictToSigmaHom_th hFun, hu]; rfl
  have huS : ∀ t, (u t : PowerSeries z.G.CC) = Du.restrictToSigmaHom z (uZ t) := fun t => by
    rw [← hju t]; exact hjZ _
  have hBA := (hB.1 (padicComplexPowerSeries p M.h) (PowerSeries z.G.CC) j g n uA u hrelA hju).2.2
  have hd : ∀ t, (u t : PowerSeries z.G.CC) - 1 =
      ∑ r, Du.restrictToSigmaHom z (M.D (s t) r) * (es (z.β (M.ab (M.b r))) - 1) := fun t => by
    rw [huS, ← map_one (Du.restrictToSigmaHom z), ← map_sub, hdz, map_sum]
    simp only [map_mul, eZ, map_sub, map_one, Du.restrictToSigmaHom_th hFun]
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
  have hjL : ∀ v, j ∘ baseChangeSectionLift mA N v = baseChangeSectionLift (Du.restrictToSigmaHom z) N (j ∘ v) := fun v => by
    rw [comp_sectionLift, hjc]
  have hQ : ∀ l l', thetaDefect (fun v v' => ProPSurfaceGroupDuality.bf u (baseChangeSectionLift (Du.restrictToSigmaHom z) N v)
      ((rescale (-1 : z.G.CC)) ∘ baseChangeSectionLift (Du.restrictToSigmaHom z) N v')) (ThetaConnection z.T) (j ∘ vK l) (j ∘ vK l') = 0 := by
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
    simp only [eZ, map_sub, map_one, Du.restrictToSigmaHom_th hFun]
  simp only [hK] at hQ
  exact ⟨N, hN', hd, fun w w' x x' hw hw' hdw hdw' =>
    eigensection_form_ode_on_cycles (Du.restrictToSigmaHom z) N u z.T (fun l => es (z.β (M.ab (M.b l))) - 1) r0 hr0 hQ w w' x x' hw hw' hdw hdw'⟩

end
end AbsoluteGrothendieck.W71.EigensectionDuality₂
