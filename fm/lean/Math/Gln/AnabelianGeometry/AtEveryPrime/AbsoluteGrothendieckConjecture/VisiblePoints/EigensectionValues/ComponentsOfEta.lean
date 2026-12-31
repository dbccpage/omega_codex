import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.ComponentsOfEta
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.BasisMultiplicitiesAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements

namespace AbsoluteGrothendieck.W80.Span
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology PowerSeries Matrix AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W80

noncomputable section

theorem eigensectionValuesAtZero_of_hypotheses_atEveryPrime (p : ℕ) [Fact p.Prime] (hEx : GenusZeroDataExistAtEveryPrime p) (hF : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hC : ClassesOfPointAtEveryPrime p)
    (hA : Act_Cut p) (hH : EtaExistsUnique p) (hR : GaussFieldAbelConverse.RestrictionStatement) (hHH : HiggsComponentsHolomorphic p) (hJ : ThetaEigenvaluePureWeightOnSigmaAtEveryPrime p)
    (hK : maximalIdealPowSmallOnSigma p) : EigensectionValuesAtZeroAtEveryPrime p := by
  intro X M z L x0 F hL A res cc hio hres hU hV hco hfac x hx
  classical
  obtain ⟨-, act, c, up, U, hP, hX, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨-, ⟨c0, c00, hl⟩, hβ, -, -, hdd, hK1, -⟩ := hC X M z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, PtAtEveryPrime.β, hcz]
  obtain ⟨hops, -, -, -, -, -, -, -, hth, -⟩ := hF z.G.CC z.G.io M.h z.β z.G.io_norm hβ
  obtain ⟨l0, l1, l2, l3⟩ := pointMap_padicInt_linear hβ
  have hc : holomorphicClosureProperties z.β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩
  have hi : ∀ a, z.β a = 0 → a = 0 := fun a ha => norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right (by simpa [ha] using hl a) c00)
  obtain ⟨⟨j, hj, -⟩, -⟩ := hO M.d M.e c up z.G.CC z.G.io z.G.θ
  rw [eβ] at hj
  let jz : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC := j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))
  have hjz : ∀ f, jz f = onZ z.G.io z.β f := fun f => hj _
  have hfix : ∀ (δ : z.G.De) f, mapSeriesCoeffs δ (jz f) = jz f := fun δ f => by
    rw [hjz]
    exact onS_fix (point_beta_mem_baseField_atEveryPrime z) δ _
  obtain ⟨-, hker, -⟩ := (hR p z.G.CC (z.G.ext hL) A).2.2.2.2 res hres
  let i : (δ : z.G.De) → δ.1 x0 = x0 → isometricAutFixing A.H := fun δ h0 =>
    ⟨δ.1, δ.2.1, fun a ha => Pn.ringAut_fixes_of_genOver hL δ.1 δ.2.2 h0 a (A.H_le ha)⟩
  have i1 : ∀ δ h0, res (i δ h0) = 1 := fun δ h0 => (hker _).mpr (Pn.ringAut_fixes_of_genOver hL δ.1 δ.2.2 h0)
  have hT0 : finsetAlgebraicOver z.G.FF {x0} := fun s hs => Finset.mem_singleton.mp hs ▸ Pn.isAlgebraicOverSubfield_generator_of_genOver hL
  have cc1 : cc 1 = 1 := by
    have h0 := hco 1 1 1 (by simp)
    simp only [mul_one, map_one, MulAut.one_apply, OneMemClass.coe_one] at h0
    exact mul_eq_left.mp h0.symm
  have D1 : M.D 1 = 0 := by
    have h0 := hX.1 1 M.V.one_mem 1 M.V.one_mem
    rw [mul_one, OpenGroupFoxCalculus.abelianCoords_one hP.2.2.1, OpenGroupFoxCalculus.binomialMonomial_zero, one_smul] at h0
    exact add_eq_left.mp h0.symm
  let b : RingAut z.G.CC → Fin M.R → PowerSeries z.G.CC := fun σ r => jz (M.D (cc σ) r)
  have hx1 : ∀ (δ : z.G.De) (h0 : δ.1 x0 = x0), δ.1 x - x = -z.β (M.ab (cc δ.1)) := fun δ h0 => by
    simpa [i1, chi_map_one] using hx (i δ h0)
  have hb1 : ∀ (δ : z.G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) r,
      b (δ.1 * τ.1) r = b δ.1 r + es (z.β (M.ab (cc δ.1))) * mapSeriesCoeffs δ (b τ.1 r) := fun δ h0 τ r => by
    have h1 : cc (δ.1 * τ.1) = cc δ.1 * cc τ.1 := by
      simpa using hco (i δ h0) τ 1 (by rw [i1 δ h0]; rfl)
    simp only [b, h1, hfix]
    rw [hX.1 _ (hV (i δ h0)) _ (hV τ), Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, hjz (th p _), hth]
  choose w hw1 hw2 using fun r => hHH _ M.h z.G z.β x (fun δ => M.ab (cc δ.1)) (fun δ => b δ.1 r) {x0} hβ
    (point_beta_mem_baseField_atEveryPrime z) hT0 (fun δ h0 => hx1 δ (h0 x0 (Finset.mem_singleton_self _)))
    (fun δ τ h0 h1 => hb1 δ (h0 x0 (Finset.mem_singleton_self _)) (i τ (h1 x0 (Finset.mem_singleton_self _))) r)
    fun ρ Ξ ρ0 ρt ρω hΞ ε ε0 => by
      obtain ⟨k, hk⟩ := hK z.G.CC z.G.io M.h z.β z.G.io_norm hβ ρ Ξ ρ0 ρt ρω hΞ ε ε0
      obtain ⟨W, W1, W2⟩ := open_D M.ex.1 hX.1 D1 k (hX.2.2.2.1 k)
      obtain ⟨T, hT, e⟩ := hfac W W1
      refine ⟨insert x0 T, fun s hs => (Finset.mem_insert.mp hs).elim (fun e => e ▸ Pn.isAlgebraicOverSubfield_generator_of_genOver hL) fun hs => ?_,
        fun δ hδ => ?_⟩
      · obtain ⟨q, q0, q1, q2⟩ := hT s hs
        exact Pn.isAlgebraicOverSubfield_trans_of_genOver hL ⟨q, q0, fun n => A.H_le (q1 n), q2⟩
      · have h1 := QuotientGroup.eq.mp (e (i δ (hδ x0 (Finset.mem_insert_self _ _))) 1
          fun s hs => hδ s (Finset.mem_insert_of_mem hs))
        rw [OneMemClass.coe_one, cc1, mul_one, inv_mem_iff] at h1
        simp only [b, hjz]
        exact hk _ (W2 _ h1 r)
  let B : RingAut z.G.CC → Fin M.R → PowerSeries z.G.CC := fun σ r => es (-x) * b σ r
  let N : Fin (M.d + 1) → Fin M.R → PowerSeries z.G.CC := fun k r => es (-x) * w r k
  have hS : hasHiggsComponents (fun δ : z.G.De => B δ.1) N := hasHiggsComponents_of_coeff hw2
  have hB1 : ∀ (δ : z.G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) r, B (δ.1 * τ.1) r = B δ.1 r + mapSeriesCoeffs δ (B τ.1 r) :=
    fun δ h0 τ r => by
    simp only [B, hb1 δ h0, map_mul, fieldExtension_map_es, mul_add, ← mul_assoc, ← expSeries_add₅]
    congr 3
    rw [RingHom.coe_coe, map_neg]
    linear_combination hx1 δ h0
  have hTh : ∀ k r, ThetaConnection z.T (N k) r = N k r := fun k r => by
    have h1 := hJ (two_le_prime_of_ctx_atEveryPrime X) M.d M.e M.R act c up U M.T hB z.G L x0 F hL A res hio hres act.G (N k) 1 act.G_open
      (fun σ hσ r => ?_) r
    · rw [eβ] at h1
      rw [Int.cast_one, one_mul] at h1
      exact h1
    have hov : z.G.IsIsometricAutomorphismOver σ.1 (res σ : padicInertiaSubgroup p) := ⟨σ.2.1, fun a => by have := hres σ a; rwa [hio] at this,
      fun k => σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_H0_le A (GaussFieldAbelConverse.GaloisRestriction.re_y_H0 A k))⟩
    have hact := hA M.d M.e act c up hB.1 z.G.CC z.G.io z.G.θ σ.1 _ hσ hov.2.1 hov.2.2
    rw [eβ] at hact ⊢
    have hB2 : ∀ (τ : isometricAutFixing A.H) r, B (σ.1 * τ.1) r = B σ.1 r + (jz.mapMatrix (U (res σ)) *ᵥ
        fun l => rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (B τ.1 l)) r := fun τ r => by
      have h2 : cc (σ.1 * τ.1) = _ := hco σ τ ⟨_, hP.1 hσ⟩ rfl
      have h3 : M.D (X.ρ ⟨_, hP.1 hσ⟩ (cc τ.1)) = auxiliaryActionDatum p act U (res σ) (M.D (cc τ.1)) :=
        hX.2.2.2.2 ⟨_, hP.1 hσ⟩ hσ _ (hV τ)
      have h4 : ∀ f, rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (jz f) = jz (openActionSubst p act (res σ) f) := fun f => by
        rw [hjz, hjz, onZ, onZ, map_substAction_eq_inertiaAction_map]
        exact hact _
      have h5 : rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (es (-x)) = es (-x) * es (z.β (M.ab (cc σ.1))) := by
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
    have h6 := congrFun (HS_eqv hEx.1 hH hS hov (jz.mapMatrix (U (res σ))) (fun δ _ _ => hfix δ _) (B σ.1)
      ⟨{x0}, hT0, fun δ hδ δ' e r => by
        have h0 := hδ x0 (Finset.mem_singleton_self _)
        have s0 : σ.1 x0 = x0 := σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_x_H A)
        have h0' : δ'.1 x0 = x0 := by simpa [s0, h0] using e x0
        have h7 := hB1 δ' h0' σ r
        rw [show δ'.1 * σ.1 = σ.1 * (i δ h0).1 from RingEquiv.ext e, hB2] at h7
        linear_combination -h7⟩ k) r
    rw [zpow_one]
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h6
    rw [← hjz]
    rfl
  let Φ : Matrix (Fin 1) (Fin M.R) (PowerSeries z.G.CC) := fun _ r => es (z.β (M.ab (M.b r))) - 1
  have hΦ : ∀ v, (Φ *ᵥ v) 0 = dd z.β (fun r => M.ab (M.b r)) v := fun v =>
    show ∑ r, Φ 0 r * v r = _ from Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hd : ∀ k, dd z.β (fun r => M.ab (M.b r)) (N k) = 0 := fun k => by
    have h1 := HS_lin hS Φ fun δ _ r => by
      simp only [Φ, map_sub, map_one, fieldExtension_map_es]
      exact congrArg (fun t => es t - 1) (δ.2.2 _ (point_beta_mem_baseField_atEveryPrime z _))
    have h2 : hasHiggsComponents (fun δ : z.G.De => Φ *ᵥ B δ.1) fun _ => 0 := ⟨fun _ => es (-x), fun n => ⟨{x0}, hT0,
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
  have hKm : ∀ k, (fun r => w r k) ∈ z.K x := fun k =>
    ((hK1 x).2.1 _).mpr ⟨⟨fun r => hw1 r k, fun r => by
      rw [hw, thetaOperator_smul₂, hTh, eigensection_derivative_es, Pi.smul_apply, smul_eq_mul]
      ring⟩, by rw [hw, dd_series_smul, hd, mul_zero]⟩
  choose u hu using fun r => hw2 r 0
  let ζ : Fin M.h → Fin (M.d + 1) → z.G.CC := fun i k =>
    (∑ r, z.G.zp (M.ab (M.b r) i) * PowerSeries.constantCoeff (w r k)) / z.G.θ k
  have h5 : ∀ (δ : z.G.De) a, δ.1 (z.G.zp a) = z.G.zp a := fun δ a => δ.2.2 _ (pointMap_io_mem_FF z.G _)
  have hG0 : z.G.IsEtaFormOf (fun δ => M.ab (cc δ.1)) ζ := by
    refine ⟨fun i => ∑ r, z.G.zp (M.ab (M.b r) i) * u r, gaussField_eventually_mono (gaussField_eventually_and (gaussField_eventually_forall_finset Finset.univ
      fun r _ => hu r) ⟨{x0}, hT0, fun δ hδ => hδ x0 (Finset.mem_singleton_self _)⟩)
      fun δ hδ => ⟨fun i k => ?_, fun l => ?_⟩⟩
    · have hf : ∀ r, δ.1 (PowerSeries.constantCoeff (w r k)) = PowerSeries.constantCoeff (w r k) := fun r => by
        have h2 := (hδ.1 r (Finset.mem_univ r)).1 k
        simpa only [coeff_zero_eq_constantCoeff, map_mul, eigensection_constantCoeff_es, one_mul] using h2
      simp only [ζ, map_div₀, map_sum, map_mul, h5, hf, δ.2.2 _ (theta_mem_baseField z.G k)]
    · have h1 : ∀ r, z.G.zp (MvPowerSeries.constantCoeff (M.D (cc δ.1) r)) -
          ∑ k, PowerSeries.constantCoeff (w r k) * z.G.zp (z.G.κ k δ) = δ.1 (u r) - u r := fun r => by
        have h2 := (hδ.1 r (Finset.mem_univ r)).2
        simp only [coeff_zero_eq_constantCoeff, map_mul, eigensection_constantCoeff_es, one_mul, b, hjz, onZ_const] at h2
        exact h2
      have h3 : M.ab (cc δ.1) = ∑ r, MvPowerSeries.constantCoeff (M.D (cc δ.1) r) • M.ab (M.b r) := by
        refine eq_of_beta_eq hc hi ?_
        have h4 := congrArg (fun f => constantCoeff (derivative (R := z.G.CC) f)) (hdd _ (hV (i δ hδ.2)))
        simp only [dd, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_sub, eigensection_derivative_es,
          eigensection_constantCoeff_es, map_one, sub_self, zero_mul, add_zero, Derivation.map_one_eq_zero, sub_zero,
          constantCoeff_C, mul_one, onZ_const] at h4
        rw [← h4, ← AddMonoidHom.mk'_apply z.β l1, map_sum]
        exact Finset.sum_congr rfl fun r _ => (l3 _ _).symm
      have hθ : ∀ k, ζ l k * z.G.θ k = ∑ r, z.G.zp (M.ab (M.b r) l) * PowerSeries.constantCoeff (w r k) :=
        fun k => div_mul_cancel₀ _ (gaussField_theta_ne_zero₂ k)
      beta_reduce
      rw [h3]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h5, hθ, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_sub, ← h1 r, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
  have hy : z.G.hy (fun δ => M.ab (cc δ.1)) = ζ :=
    (hH _ M.h z.G).1 _ _ _ (Classical.epsilon_spec (p := z.G.IsEtaFormOf fun δ => M.ab (cc δ.1)) ⟨ζ, hG0⟩) hG0
  intro k
  refine ⟨(z.G.θ k)⁻¹ • (fun r => w r k), (z.K x).smul_mem _ (hKm k), fun i => ?_⟩
  rw [hy]
  simp only [AbsoluteGrothendieck.W72.ev0, Pi.smul_apply, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C, ζ,
    div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

end

end AbsoluteGrothendieck.W80.Span
