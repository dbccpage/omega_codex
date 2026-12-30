import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.EigensectionCount.PointEigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.EigensectionCount.TwistedCoboundarySolution
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.EigensectionCount
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch Filter Topology PowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : R.CtxAtEveryPrime p} (M : WeightOneQuotientModuleAtEveryPrime X) (G : GaussField₂ p (M.d + 1))

theorem dec_lin_atEveryPrime (a) : M.β G a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * M.β G (Pi.single i 1) :=
  (restrictionToSigmaRingHom_holds p M.d 0 M.c Fin.elim0 G.CC G.io G.θ).2.2.1 M.bare.1.2.2.1 a

theorem dec_mem_atEveryPrime (a) : M.β G a ∈ G.FF :=
  show ∑ j, G.θ j * G.io (M.c j (toV p a)) ∈ G.FF from Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (theta_mem_baseField G j) (pointMap_io_mem_FF G _)

theorem dec_inj_atEveryPrime (a) (ha : M.β G a = 0) : a = 0 := by
  have h1 : toV p a = 0 := M.bare.1.2.2.2.2.1 _ fun j => by
    have h2 := norm_le_norm_sum_gaussVariable_mul G (fun j => M.c j (toV p a)) j
    rw [show ∑ l, G.θ l * G.io (M.c l (toV p a)) = 0 from ha, norm_zero] at h2
    exact norm_le_zero_iff.mp h2
  funext i
  exact Subtype.ext (congrFun h1 i)

theorem dec_act_atEveryPrime {σ : RingAut G.CC} (u : X.H0) (hu : (u : padicInertiaSubgroup p) ∈ M.act.G) (h : G.IsIsometricAutomorphismOver σ (u : padicInertiaSubgroup p))
    {v : X.F} (hv : v ∈ M.V) : G.io (chi p (u : padicInertiaSubgroup p)) * σ (M.β G (M.ab v)) = M.β G (M.ab (X.ρ u v)) := by
  have h1 : toV p (M.ab (X.ρ u v)) = M.act u (toV p (M.ab v)) := funext fun i => M.pair.2.2.2.2 u hu v hv i
  simp only [WeightOneQuotientModuleAtEveryPrime.β, beta, map_sum, map_mul, h.2.1, h.2.2, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [M.bare.1.2.2.2.2.2.1 u hu, map_mul, rankOneBaseCp_iota_eq_zc, show G.io (GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p u)) = G.io (chi p (u : padicInertiaSubgroup p))
    from rfl, show (u : padicInertiaSubgroup p) • M.c j (toV p (M.ab v)) = ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • M.c j (toV p (M.ab v)) from rfl]
  ring

theorem dd_onZ_eq_es_sub_one_atEveryPrime {v : X.F} (hv : v ∈ M.V) :
    dd (M.β G) M.δ (fun r => onZ G.io (M.β G) (M.D v r)) = es (M.β G (M.ab v)) - 1 := by
  obtain ⟨⟨j, hj, -⟩, -⟩ := restrictionToSigmaRingHom_holds p M.d 0 M.c Fin.elim0 G.CC G.io G.θ
  let jz : padicIntMvPowerSeries p (M.d + 1 + 0) →+* PowerSeries G.CC := j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))
  have hjz : ∀ f, jz f = onZ G.io (M.β G) f := fun f => hj _
  have h1 := congrArg jz (dZ_foxDerivative_eq_th_sub_one M.free M.pair.2.2.1 M.isFoxDerivationMatrix₄.1 M.isFoxDerivationMatrix₄.2.1 M.isFoxDerivationMatrix₄.2.2.2.1 ⟨v, hv⟩)
  simp only [dZ, map_sum jz, map_mul jz, map_sub jz, map_one jz] at h1
  simp only [hjz, onZ_th_eq_es₂ (dec_lin_atEveryPrime M G)] at h1
  exact h1

theorem dec_exp_atEveryPrime {l : X.F → ℤ_[p]} (hl : IsHom p M.V l) {v : X.F} (hv : v ∈ M.V) :
    l v = ∑ r, MvPowerSeries.constantCoeff (M.D v r) * l (M.b r) := by
  have h1 := AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.hom_eq_sum_mul_padicAbelianization M.free (fun v : M.V => l v) (fun v w => hl.2 _ v.2 _ w.2)
    (fun k => (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ k).comp_continuous hl.1.domRestrict) ⟨v, hv⟩
  refine h1.trans (Finset.sum_congr rfl fun r _ => ?_)
  have h2 := AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.hom_eq_sum_mul_padicAbelianization M.free (fun v : M.V => MvPowerSeries.constantCoeff (M.D v r))
    (fun v w => by
      rw [Subgroup.coe_mul, M.isFoxDerivationMatrix₄.1 _ v.2 _ w.2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
        OpenGroupFoxCalculus.constantCoeff_binomialMonomial, one_mul]) (fun k => by
      have h3 : ∀ f ∈ padicSeriesMaximalIdeal p (M.d + 1 + 0) ^ k,
          ((PadicInt.toZModPow k).comp MvPowerSeries.constantCoeff) f = 0 := fun f hf => by
        have h4 : (padicSeriesMaximalIdeal p (M.d + 1 + 0)).map MvPowerSeries.constantCoeff ≤ Ideal.span {(p : ℤ_[p])} := by
          rw [padicSeriesMaximalIdeal, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, rfl | ⟨i, rfl⟩, rfl⟩
          · simp
          · simp
        have h5 := Ideal.mem_map_of_mem (MvPowerSeries.constantCoeff (σ := Fin (M.d + 1 + 0)) (R := ℤ_[p])) hf
        rw [Ideal.map_pow] at h5
        replace h5 := Ideal.pow_right_mono h4 k h5
        rw [Ideal.span_singleton_pow, ← PadicInt.ker_toZModPow] at h5
        exact h5
      exact (M.isFoxDerivationMatrix₄.2.2.2.1 k r).comp (Ideal.Quotient.lift _ _ h3)) ⟨v, hv⟩
  have h6 : ∀ j, M.D (M.b j) = Pi.single j 1 := M.isFoxDerivationMatrix₄.2.1
  simp only [h6, Pi.single_apply, apply_ite MvPowerSeries.constantCoeff, map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
  rw [h2, mul_comm]

theorem dec_pt0_atEveryPrime (hJ : CharacterVectorIsSenEigenvectorAtEveryPrime p) : SectionGivesEigensectionsAtEveryPrime p := by
  intro X M G L x0 F hL A res cc hio hres hU hV hco hfac hη
  classical
  have S : dec_S_atEveryPrime A res M.V cc := ⟨hio, hres, hV, hco, hfac⟩
  have hH := etaExistsUnique_holds₂ p
  set β := M.β G with eβ
  set act := M.act
  set c := M.c
  set U := M.U
  have hP := M.pair
  have hX := M.isFoxDerivationMatrix₄
  have hB := M.bare
  have hβ : ∀ a, β a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1) := dec_lin_atEveryPrime M G
  have hm : ∀ a, β a ∈ G.FF := dec_mem_atEveryPrime M G
  have hth := onZ_th_eq_es₂ hβ
  have hdd : ∀ v ∈ M.V, dd β M.δ (fun r => onZ G.io β (M.D v r)) = es (β (M.ab v)) - 1 := fun v hv => dd_onZ_eq_es_sub_one_atEveryPrime M G hv
  obtain ⟨l0, l1, l2, l3⟩ := pointMap_padicInt_linear hβ
  obtain ⟨x, hx⟩ := S.sol M.V_open hP.2.2.1 hβ hm (fun σ τ => by
    have hu := hU (res σ).2
    rw [hco σ τ ⟨_, hP.1 hu⟩ rfl, OpenGroupFoxCalculus.abelianCoords_mul hP.2.2.1 (hV σ) ((hP.2.1 ⟨_, hP.1 hu⟩ hu _).mpr (hV τ)), l1]
    exact congrArg _ (dec_act_atEveryPrime M G ⟨_, hP.1 hu⟩ hu (S.isometricAut_lies_over_res σ) (hV τ)).symm) hη
  obtain ⟨⟨j, hj, -⟩, -⟩ := restrictionToSigmaRingHom_holds p M.d 0 c Fin.elim0 G.CC G.io G.θ
  let jz : padicIntMvPowerSeries p (M.d + 1 + 0) →+* PowerSeries G.CC := j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))
  have hjz : ∀ f, jz f = onZ G.io β f := fun f => hj _
  have hfix : ∀ (δ : G.De) f, mapSeriesCoeffs δ (jz f) = jz f := fun δ f => by
    rw [hjz]
    exact onS_fix hm δ _
  let i : (δ : G.De) → δ.1 x0 = x0 → isometricAutFixing A.H := fun δ h0 =>
    ⟨δ.1, δ.2.1, fun a ha => Pn.ringAut_fixes_of_genOver hL δ.1 δ.2.2 h0 a (A.H_le ha)⟩
  have i1 : ∀ δ h0, res (i δ h0) = 1 := S.i1
  have hT0 : finsetAlgebraicOver G.FF {x0} := fun s hs => Finset.mem_singleton.mp hs ▸ Pn.isAlgebraicOverSubfield_generator_of_genOver hL
  have D1 : M.D 1 = 0 := by
    have h0 := hX.1 1 M.V.one_mem 1 M.V.one_mem
    rw [mul_one, OpenGroupFoxCalculus.abelianCoords_one hP.2.2.1, OpenGroupFoxCalculus.binomialMonomial_zero, one_smul] at h0
    exact add_eq_left.mp h0.symm
  let b : RingAut G.CC → Fin M.R → PowerSeries G.CC := fun σ r => jz (M.D (cc σ) r)
  have hx1 : ∀ (δ : G.De) (h0 : δ.1 x0 = x0), δ.1 x - x = -β (M.ab (cc δ.1)) := fun δ h0 => by
    simpa [i1, chi_map_one] using hx (i δ h0)
  have hb1 : ∀ (δ : G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) r,
      b (δ.1 * τ.1) r = b δ.1 r + es (β (M.ab (cc δ.1))) * mapSeriesCoeffs δ (b τ.1 r) := fun δ h0 τ r => by
    have h1 : cc (δ.1 * τ.1) = cc δ.1 * cc τ.1 := S.mul (i δ h0) τ (i1 δ h0)
    simp only [b, h1, hfix]
    rw [hX.1 _ (hV (i δ h0)) _ (hV τ), Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, hjz (th p _), hth]
  choose w hw1 hw2 using fun r => higgsComponentsHolomorphic_holds p _ (M.d + 1 + 0) G β x (fun δ => M.ab (cc δ.1)) (fun δ => b δ.1 r) {x0} hβ
    hm hT0 (fun δ h0 => hx1 δ (h0 x0 (Finset.mem_singleton_self _)))
    (fun δ τ h0 h1 => hb1 δ (h0 x0 (Finset.mem_singleton_self _)) (i τ (h1 x0 (Finset.mem_singleton_self _))) r)
    fun ρ Ξ ρ0 ρt ρω hΞ ε ε0 => by
      obtain ⟨k, hk⟩ := w71_Cont p G.CC G.io (M.d + 1 + 0) β G.io_norm hβ ρ Ξ ρ0 ρt ρω hΞ ε ε0
      obtain ⟨W, W1, W2⟩ := open_D M.V_open hX.1 D1 k (hX.2.2.2.1 k)
      exact gaussField_eventually_mono (S.ev W W1) fun δ hδ => by
        simp only [b, hjz]
        exact hk _ (W2 _ hδ.2 r)
  let B : RingAut G.CC → Fin M.R → PowerSeries G.CC := fun σ r => es (-x) * b σ r
  let N : Fin (M.d + 1) → Fin M.R → PowerSeries G.CC := fun k r => es (-x) * w r k
  have hS : hasHiggsComponents (fun δ : G.De => B δ.1) N := hasHiggsComponents_of_coeff hw2
  have hB1 : ∀ (δ : G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) r, B (δ.1 * τ.1) r = B δ.1 r + mapSeriesCoeffs δ (B τ.1 r) :=
    fun δ h0 τ r => by
    simp only [B, hb1 δ h0, map_mul, fieldExtension_map_es, mul_add, ← mul_assoc, ← expSeries_add₅]
    congr 3
    rw [RingHom.coe_coe, map_neg]
    linear_combination hx1 δ h0
  have hTh : ∀ k r, ThetaConnection (M.RestrictedSenMatrix G) (N k) r = N k r := fun k r => by
    have h1 := hJ (two_le_prime_of_context_atEveryPrime₄ X) M.d 0 M.R act c Fin.elim0 U M.T hB G L x0 F hL A res hio hres act.G (N k) 1 act.G_open
      (fun σ hσ r => ?_) r
    · rw [Int.cast_one, one_mul] at h1
      exact h1
    have hov := S.isometricAut_lies_over_res σ
    have hact := restrictionEquivariance_holds p M.d 0 act c Fin.elim0 hB.1 G.CC G.io G.θ σ.1 _ hσ hov.2.1 hov.2.2
    have hB2 : ∀ (τ : isometricAutFixing A.H) r, B (σ.1 * τ.1) r = B σ.1 r + (jz.mapMatrix (U (res σ)) *ᵥ
        fun l => rescaleMapHom σ.1 (G.io (chi p (res σ : padicInertiaSubgroup p))) (B τ.1 l)) r := fun τ r => by
      have h2 : cc (σ.1 * τ.1) = _ := hco σ τ ⟨_, hP.1 hσ⟩ rfl
      have h3 : M.D (X.ρ ⟨_, hP.1 hσ⟩ (cc τ.1)) = auxiliaryActionDatum p act U (res σ) (M.D (cc τ.1)) :=
        hX.2.2.2.2 ⟨_, hP.1 hσ⟩ hσ _ (hV τ)
      have h4 : ∀ f, rescaleMapHom σ.1 (G.io (chi p (res σ : padicInertiaSubgroup p))) (jz f) = jz (openActionSubst p act (res σ) f) := fun f => by
        rw [hjz, hjz, onZ, onZ, map_substAction_eq_inertiaAction_map]
        exact hact _
      have h5 : rescaleMapHom σ.1 (G.io (chi p (res σ : padicInertiaSubgroup p))) (es (-x)) = es (-x) * es (β (M.ab (cc σ.1))) := by
        rw [semilinearMap_es, ← expSeries_add₅, RingHom.coe_coe, map_neg]
        congr 1
        linear_combination -hx σ
      simp only [B, b, h2]
      rw [hX.1 _ (hV σ) _ ((hP.2.1 ⟨_, hP.1 hσ⟩ hσ _).mpr (hV τ)), h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        map_add, map_mul, hjz (th p _), hth, mul_add]
      congr 1
      simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul, h4, h5, Finset.mul_sum, RingHom.mapMatrix_apply,
        Matrix.map_apply]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h6 := congrFun (HS_eqv (w71_Ex_atEveryPrime p).1 hH hS hov (jz.mapMatrix (U (res σ))) (fun δ _ _ => hfix δ _) (B σ.1)
      ⟨{x0}, hT0, fun δ hδ δ' e r => by
        have h0 := hδ x0 (Finset.mem_singleton_self _)
        have s0 : σ.1 x0 = x0 := σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_x_H A)
        have h0' : δ'.1 x0 = x0 := by simpa [s0, h0] using e x0
        have h7 := hB1 δ' h0' σ r
        rw [show δ'.1 * σ.1 = σ.1 * (i δ h0).1 from RingEquiv.ext e, hB2] at h7
        linear_combination -h7⟩ k) r
    rw [zpow_one]
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h6
    exact congrArg (· * _) (hjz _).symm
  let Φ : Matrix (Fin 1) (Fin M.R) (PowerSeries G.CC) := fun _ r => es (β (M.ab (M.b r))) - 1
  have hΦ : ∀ v, (Φ *ᵥ v) 0 = dd β M.δ v := fun v =>
    show ∑ r, Φ 0 r * v r = _ from Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hd : ∀ k, dd β M.δ (N k) = 0 := fun k => by
    have h1 := HS_lin hS Φ fun δ _ r => by
      simp only [Φ, map_sub, map_one, fieldExtension_map_es]
      exact congrArg (fun t => es t - 1) (δ.2.2 _ (hm _))
    have h2 : hasHiggsComponents (fun δ : G.De => Φ *ᵥ B δ.1) fun _ => 0 := ⟨fun _ => es (-x), fun n => ⟨{x0}, hT0,
      fun δ hδ r => ⟨fun _ => by simp, by
        have h0 := hδ x0 (Finset.mem_singleton_self _)
        have h3 : (Φ *ᵥ B δ.1) r = mapSeriesCoeffs δ (es (-x)) - es (-x) := by
          rw [Subsingleton.elim r 0, hΦ, show B δ.1 = es (-x) • b δ.1 from rfl, dd_series_smul]
          simp only [b, hjz]
          rw [hdd _ (hV (i δ h0)), fieldExtension_map_es, mul_sub, ← expSeries_add₅, mul_one, RingHom.coe_coe, map_neg]
          congr 2
          linear_combination hx1 δ h0
        simp [h3]⟩⟩⟩
    rw [← hΦ]
    exact congrFun (congrFun (HS_uniq hH h1 h2) k) 0
  have ee : es x * es (-x) = 1 := by rw [← expSeries_add₅, add_neg_cancel, expSeries_zero₅]
  have hw : ∀ k, (fun r => w r k) = es x • N k := fun k => funext fun r => by
    simp only [N, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ee, one_mul]
  refine ⟨x, fun k => ⟨fun r => w r k, ⟨fun r => hw1 r k, fun r => by
    rw [hw, thetaOperator_smul₂, hTh, eigensection_derivative_es, Pi.smul_apply, smul_eq_mul]
    ring⟩, by rw [hw, dd_series_smul, hd, mul_zero],
    ⟨{x0}, hT0, fun δ hδ => hx1 δ (hδ x0 (Finset.mem_singleton_self _))⟩, fun l hl => ?_⟩⟩
  choose u hu using fun r => hw2 r 0
  have hl' : ∀ i, IsHom p M.V fun y => ![l y] i := fun i => by simpa using hl
  have hG0 : G.IsEtaFormOf (fun δ => ![l (cc δ.1)]) fun _ k => (∑ r, constantCoeff (w r k) * G.zp (l (M.b r))) / G.θ k := by
    refine ⟨fun _ => ∑ r, G.zp (l (M.b r)) * u r, gaussField_eventually_mono (gaussField_eventually_and (gaussField_eventually_forall_finset Finset.univ fun r _ => hu r)
      ⟨{x0}, hT0, fun δ hδ => hδ x0 (Finset.mem_singleton_self _)⟩) fun δ hδ => ?_⟩
    have h5 : ∀ a, δ.1 (G.zp a) = G.zp a := fun a => δ.2.2 _ (pointMap_io_mem_FF G _)
    have h1 := fun r => hδ.1 r (Finset.mem_univ r)
    simp only [coeff_zero_eq_constantCoeff, map_mul, eigensection_constantCoeff_es, one_mul, b, hjz, onZ_const] at h1
    refine ⟨fun _ k => by
      rw [map_div₀, map_sum, δ.2.2 _ (theta_mem_baseField G k)]
      simp only [map_mul, h5, (h1 _).1], fun t => ?_⟩
    have e : ∀ k, (∑ r, constantCoeff (w r k) * G.zp (l (M.b r))) / G.θ k * G.θ k =
        ∑ r, constantCoeff (w r k) * G.zp (l (M.b r)) := fun k => div_mul_cancel₀ _ (gaussField_theta_ne_zero₂ k)
    have h3 : l (cc δ.1) = ∑ r, MvPowerSeries.constantCoeff (M.D (cc δ.1) r) * l (M.b r) :=
      dec_exp_atEveryPrime M hl (hV (i δ hδ.2))
    have h6 : ∀ r, δ.1 (u r) = u r + (G.zp (MvPowerSeries.constantCoeff (M.D (cc δ.1) r)) -
        ∑ j, constantCoeff (w r j) * G.zp (G.κ j δ)) := fun r => eq_add_of_sub_eq' (h1 r).2.symm
    rw [Subsingleton.elim t 0]
    simp only [e, Matrix.cons_val_zero, map_sum, map_mul, h5, h6, Finset.sum_mul, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h3, map_sum, Finset.sum_comm, add_sub_cancel_left]
    congr 1
    · exact Finset.sum_congr rfl fun r _ => by rw [map_mul, mul_comm]
    · exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
  have h7 := congrFun (congrFun ((hH _ 1 G).1 _ _ _ ((hH _ 1 G).2.1 _ (S.galoisHom_comp_cocycle M.V_open hl')).1 hG0) 0) k
  rw [h7, div_mul_cancel₀ _ (gaussField_theta_ne_zero₂ k)]

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.EigensectionCount
