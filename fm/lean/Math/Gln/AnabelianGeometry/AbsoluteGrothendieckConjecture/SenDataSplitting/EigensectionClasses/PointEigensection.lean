import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.HiggsComponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.RankAdditivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.ArithmeticTorsor
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.AlgebraicGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightStatement

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def maximalIdealPowSmallOnSigma (p : ℕ) [Fact p.Prime] : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h : ℕ) (β : (Fin h → ℤ_[p]) → CC),
    (∀ a, ‖io a‖ = ‖a‖) → (∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) →
    ∀ (r : ℝ) (Ξ : Finset (Fin h → ℤ_[p])), 0 < r → (∃ t : CC, ‖t‖ = r) → (∀ a, r * ‖β a‖ ≠ expConvergenceRadius p) →
      (∀ a, ∃! ξ, ξ ∈ Ξ ∧ r * ‖β (a - ξ)‖ < expConvergenceRadius p) → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ f ∈ padicSeriesMaximalIdeal p h ^ k,
      ∃ u, Rep β r (onZ io β f) Ξ u ∧ ∀ a ∈ Ξ, ∀ n, ‖coeff n (u a)‖ * r ^ n ≤ ε

theorem onS_fix {g h : ℕ} {G : GaussField₂ p g} {β : (Fin h → ℤ_[p]) → G.CC} (hm : ∀ a, β a ∈ G.FF) (δ : G.De)
    (f : padicComplexPowerSeries p h) : mapSeriesCoeffs δ (onS G.io β f) = onS G.io β f := by
  have hs : MvPowerSeries.HasSubst fun i : Fin h => es (β (Pi.single i 1)) - 1 :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      show constantCoeff (es _ - 1) = 0
      rw [map_sub, eigensection_constantCoeff_es, map_one, sub_self]
  refine (MvPowerSeries.map_subst hs (h := (δ.1 : G.CC →+* G.CC)) _).trans ?_
  rw [MvPowerSeries.map_map, show (δ.1 : G.CC →+* G.CC).comp G.io = G.io from
    RingHom.ext fun a => δ.2.2 _ (pointMap_io_mem_FF G a), onS]
  congr 1
  funext i
  show mapSeriesCoeffs δ (es _ - 1) = _
  rw [map_sub, map_one, fieldExtension_map_es]
  exact congrArg (fun t => es t - 1) (δ.2.2 _ (hm _))

theorem onZ_const {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} {io : ℂ_[p] →+* CC}
    {β : (Fin h → ℤ_[p]) → CC} (f : padicIntMvPowerSeries p h) :
    constantCoeff (onZ io β f) = io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff f)) := by
  have h0 : ∀ i : Fin h, MvPowerSeries.constantCoeff (es (β (Pi.single i 1)) - 1) = 0 := fun i => by
    show constantCoeff (es _ - 1) = 0
    rw [map_sub, eigensection_constantCoeff_es, map_one, sub_self]
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero h0
  set c := io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff f))
  have h1 := MvPowerSeries.constantCoeff_subst_eq_zero hs h0
    (f := MvPowerSeries.map io (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f) - MvPowerSeries.C c) (by simp [c])
  rw [← MvPowerSeries.coe_substAlgHom hs, map_sub, map_sub, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C,
    MvPowerSeries.constantCoeff_C] at h1
  exact sub_eq_zero.mp h1

theorem open_D {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} (hV : IsOpen (V : Set F)) {h R : ℕ}
    {ab : F → Fin h → ℤ_[p]} {D : F → Fin R → padicIntMvPowerSeries p h} (h1 : ∀ v ∈ V, ∀ y ∈ V, D (v * y) = D v + th p (ab v) • D y)
    (h0 : D 1 = 0) (k : ℕ)
    (h3 : ∀ i : Fin R, IsLocallyConstant fun y : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D (y : F) i)) :
    ∃ W : Subgroup F, IsOpen (W : Set F) ∧ ∀ v ∈ W, ∀ i, D v i ∈ padicSeriesMaximalIdeal p h ^ k := by
  let W : Subgroup F :=
    { carrier := {v | v ∈ V ∧ ∀ i, D v i ∈ padicSeriesMaximalIdeal p h ^ k}
      one_mem' := ⟨V.one_mem, fun i => by rw [h0]; exact Ideal.zero_mem _⟩
      mul_mem' := fun {a b} ha hb => ⟨V.mul_mem ha.1 hb.1, fun i => by
        rw [h1 a ha.1 b hb.1]
        exact Ideal.add_mem _ (ha.2 i) (Ideal.mul_mem_left _ _ (hb.2 i))⟩
      inv_mem' := fun {a} ha => ⟨V.inv_mem ha.1, fun i => by
        have h4 := congrFun (h1 a⁻¹ (V.inv_mem ha.1) a ha.1) i
        rw [inv_mul_cancel, h0, Pi.zero_apply, Pi.add_apply] at h4
        rw [eq_neg_of_add_eq_zero_left h4.symm]
        exact neg_mem (Ideal.mul_mem_left _ _ (ha.2 i))⟩ }
  refine ⟨W, ?_, fun v hv => hv.2⟩
  have h5 := hV.isOpenMap_subtype_val _ (isOpen_iInter_of_finite fun i => (h3 i).isOpen_fiber 0)
  convert h5 using 1
  ext v
  simp only [Set.mem_image, Set.mem_iInter, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨fun hv => ⟨⟨v, hv.1⟩, hv.2, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩⟩

theorem point_eigensection_of_higgsComponentsHolomorphic (hEx : GenusZeroDataExist p) (hF : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hC : ClassesOfPoint p) (hA : Act_Cut p)
    (hH : EtaExistsUnique p) (hR : GaussFieldAbelConverse.RestrictionStatement) (hHH : HiggsComponentsHolomorphic p) (hJ : ThetaEigenvaluePureWeightOnSigma p) (hK : maximalIdealPowSmallOnSigma p) :
    Pn.eigensectionInKernelExists₂ p := by
  intro X M z L x0 F hL A res cc hio hres hU hV hco hfac hne _ x hx
  classical
  obtain ⟨-, act, c, up, U, hP, hX, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨-, ⟨c0, c00, hl⟩, hβ, -, -, hdd, hK1, -⟩ := hC X M z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, Pt.β, hcz]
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
    exact onS_fix (point_beta_mem_baseField z) δ _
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
    (point_beta_mem_baseField z) hT0 (fun δ h0 => hx1 δ (h0 x0 (Finset.mem_singleton_self _)))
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
    have h1 := hJ (three_le_prime_of_ctx₃ X) M.d M.e M.R act c up U M.T hB z.G L x0 F hL A res hio hres act.G (N k) 1 act.G_open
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
      exact congrArg (fun t => es t - 1) (δ.2.2 _ (point_beta_mem_baseField z _))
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
  by_contra hn
  have := (hK1 x).1
  have h0 : z.K x = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
  have hz : ∀ k r, w r k = 0 := fun k r => by
    have h1 : (fun r => w r k) ∈ z.K x := ((hK1 x).2.1 _).mpr ⟨⟨fun r => hw1 r k, fun r => by
      rw [hw, thetaOperator_smul₂, hTh, eigensection_derivative_es, Pi.smul_apply, smul_eq_mul]
      ring⟩, by rw [hw, dd_series_smul, hd, mul_zero]⟩
    rw [h0] at h1
    exact congrFun h1 r
  choose u hu using fun r => hw2 r 0
  have hG0 : z.G.IsEtaFormOf (fun δ => M.ab (cc δ.1)) 0 := by
    refine ⟨fun i => ∑ r, z.G.zp (M.ab (M.b r) i) * u r, gaussField_eventually_mono (gaussField_eventually_and (gaussField_eventually_forall_finset Finset.univ fun r _ => hu r)
      ⟨{x0}, hT0, fun δ hδ => hδ x0 (Finset.mem_singleton_self _)⟩) fun δ hδ => ⟨by simp, fun l => ?_⟩⟩
    have h1 : ∀ r, z.G.zp (MvPowerSeries.constantCoeff (M.D (cc δ.1) r)) = δ.1 (u r) - u r := fun r => by
      have h2 := (hδ.1 r (Finset.mem_univ r)).2
      simp only [hz, mul_zero, map_zero, zero_mul, Finset.sum_const_zero, sub_zero, coeff_zero_eq_constantCoeff,
        map_mul, eigensection_constantCoeff_es, one_mul, b, hjz, onZ_const] at h2
      exact h2
    have h3 : M.ab (cc δ.1) = ∑ r, MvPowerSeries.constantCoeff (M.D (cc δ.1) r) • M.ab (M.b r) := by
      refine eq_of_beta_eq hc hi ?_
      have h4 := congrArg (fun f => constantCoeff (derivative (R := z.G.CC) f)) (hdd _ (hV (i δ hδ.2)))
      simp only [dd, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_sub, eigensection_derivative_es, eigensection_constantCoeff_es,
        map_one, sub_self, zero_mul, add_zero, Derivation.map_one_eq_zero, sub_zero, constantCoeff_C, mul_one,
        onZ_const] at h4
      rw [← h4, ← AddMonoidHom.mk'_apply z.β l1, map_sum]
      exact Finset.sum_congr rfl fun r _ => (l3 _ _).symm
    have h5 : ∀ a, δ.1 (z.G.zp a) = z.G.zp a := fun a => δ.2.2 _ (pointMap_io_mem_FF z.G _)
    beta_reduce
    rw [h3]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h1, h5, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, sub_zero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  exact hne ((hH _ M.h z.G).1 _ _ _ (Classical.epsilon_spec (p := z.G.IsEtaFormOf fun δ => M.ab (cc δ.1)) ⟨0, hG0⟩) hG0)

end
end AbsoluteGrothendieck.W71.Ch
