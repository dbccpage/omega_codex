import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.PointMapFoxDerivatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Notation

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ch
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem point_beta_eq_sum_single₂_atEveryPrime (z : PtAtEveryPrime M) (a : M.B) : z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1) := by
  simp only [PtAtEveryPrime.β, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form_eq_sum_form_single, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

theorem point_beta_mem_gaussField_atEveryPrime (z : PtAtEveryPrime M) (a : M.B) : z.β a ∈ z.G.FF :=
  z.G.FF.sum_mem fun j _ => z.G.FF.mul_mem (theta_mem_baseField z.G j) (pointMap_io_mem_FF z.G _)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ch

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ch
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology PowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem two_le_prime_of_freeGroup_atEveryPrime (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h1 := X.hyp.1.1
  have h2 := (Fact.out : p.Prime).two_le
  omega

theorem cyclotomic_mul_aut_beta_ab_atEveryPrime (z : PtAtEveryPrime M) {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) {σ : RingAut z.G.CC} (u : X.H0)
    (hu : (u : padicInertiaSubgroup p) ∈ U) (h : z.G.IsIsometricAutomorphismOver σ (u : padicInertiaSubgroup p)) {v : X.F} (hv : v ∈ M.V) :
    z.G.io (chi p (u : padicInertiaSubgroup p)) * σ (z.β (M.ab v)) = z.β (M.ab (X.ρ u v)) := by
  simp only [PtAtEveryPrime.β, map_sum, map_mul, h.2.1, h.2.2, hU.2.2.2 u hu v hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

open Classical in
theorem finrank_eigenspace_le_twisted_atEveryPrime (hEx : MarkedGroupDataExistAtEveryPrime p) (hF : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (h0 : FreeModuleSplittingOnSigmaAtEveryPrime p) (hS : SplittingProperty p)
    (hD : EquivariantMapCommutesThetaAtEveryPrime p) (hA : Act_Cut p) (z : PtAtEveryPrime M) :
    holomorphicClosureProperties z.β ∧ (∀ a, z.β a = 0 → a = 0) ∧
    (∃ x w i0, EigBasis p z.β z.T x w ∧ x i0 = 0 ∧ dd z.β (fun r => M.ab (M.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd z.β (fun r => M.ab (M.b r)) (w i) = 0) ∧
    (∀ v ∈ M.V, dd z.β (fun r => M.ab (M.b r)) (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab v)) - 1) ∧
    ∃ U, z.Grp U ∧ ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → ∀ y,
      Module.finrank z.G.CC (Eig z.β z.T y) ≤ Module.finrank z.G.CC (Eig z.β z.T (z.G.io (chi p u) * σ y)) := by
  have hp := two_le_prime_of_freeGroup_atEveryPrime X
  obtain ⟨-, act, c, up, U, hP, hX, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, PtAtEveryPrime.β, hcz]
  have hβ := point_beta_eq_sum_single₂_atEveryPrime z
  have hF' := hF z.G.CC z.G.io M.h z.β z.G.io_norm hβ
  obtain ⟨hops, -, -, -, -, -, hL3, -, hth, hon⟩ := hF'
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hβ
  have hc : holomorphicClosureProperties z.β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩
  have hi : ∀ a, z.β a = 0 → a = 0 := fun a ha => by
    have h1 : toV p a = 0 := hB.1.2.2.2.2.1 _ fun j => by
      have h2 := norm_le_norm_sum_gaussVariable_mul z.G (fun j => form (z.c j) a) j
      rw [show ∑ l, z.G.θ l * z.G.io (form (z.c l) a) = 0 from ha, norm_zero] at h2
      rw [hcz]
      exact norm_le_zero_iff.mp h2
    funext i
    exact Subtype.ext (congrFun h1 i)
  obtain ⟨⟨j, hj, -⟩, -, -, hE⟩ := hO M.d M.e c up z.G.CC z.G.io z.G.θ
  rw [eβ] at hj hE
  obtain ⟨H0, H1, n1, c', hGal, hSen⟩ := hB.2
  obtain ⟨t, u0, hL⟩ := hSen.2.2.2.2.1
  have hE' := (hE act t u0 hB.1 hL).2.2
  let jz : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC := j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))
  have hjz : ∀ f, jz f = onZ z.G.io z.β f := fun f => hj _
  have hdZ := dZ_foxDerivative_eq_th_sub_one M.ex.2.1 hP.2.2.1 hX.1 hX.2.1 hX.2.2.2.1
  have hdd : ∀ m, dd z.β (fun r => M.ab (M.b r)) (fun r => onZ z.G.io z.β (m r)) =
      jz (dZ p (fun r => M.ab (M.b r)) m) := fun m => by
    simp only [dd, dZ, map_sum jz, map_mul jz, map_sub jz, map_one jz]
    simp only [hjz, hth]
  have hv : ∀ v ∈ M.V, dd z.β (fun r => M.ab (M.b r)) (fun r => onZ z.G.io z.β (M.D v r)) =
      es (z.β (M.ab v)) - 1 := fun v hv => by
    rw [hdd, hdZ ⟨v, hv⟩, map_sub, map_one, hjz, hth]
  have hH0 := hD hp M.d M.e M.R act c up U M.T hB act.G (fun r => th p (M.ab (M.b r)) - 1) act.G_open
    (fun σ hσ r => by
      have h1 := hX.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ (M.b r) (M.b r).2
      have h2 : M.D (M.b r) = Pi.single r 1 := hX.2.1 r
      rw [h2, OpenGroupFoxCalculus.omv_single_eq_column] at h1
      have h3 := hdZ ⟨_, (hP.2.1 ⟨σ, hP.1 hσ⟩ hσ _).mpr (M.b r).2⟩
      have h4 : M.D (X.ρ ⟨σ, hP.1 hσ⟩ (M.b r)) = fun i => U σ i r := h1
      rw [h4, OpenGroupFoxCalculus.binomialMonomial_action_eq_openActionSubst hP ⟨σ, hP.1 hσ⟩ hσ (M.b r).2] at h3
      refine h3.trans ?_
      rw [eq_sub_of_add_eq (OpenGroupFoxCalculus.openActionSubst_add act σ (th p (M.ab (M.b r)) - 1) 1).symm, sub_add_cancel,
        OpenGroupFoxCalculus.openActionSubst_map_one]) t u0 hL
  have hH : ∀ v, dd z.β (fun r => M.ab (M.b r)) (ThetaConnection z.T v) =
      PowerSeries.X * derivative (R := z.G.CC) (dd z.β (fun r => M.ab (M.b r)) v) := fun v => by
    have h1 : ∀ r, PowerSeries.X * derivative (R := z.G.CC) (es (z.β (M.ab (M.b r))) - 1) =
        ∑ l, z.T l r * (es (z.β (M.ab (M.b l))) - 1) := fun r => by
      have h2 := congrArg j (hH0 r)
      have h3 : ∀ l, j (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (M.ab (M.b l)) - 1)) = es (z.β (M.ab (M.b l))) - 1 :=
        fun l => by rw [← hth, ← hjz, ← map_one jz, ← map_sub]; rfl
      rw [hj, hE', ← hj, h3, map_sum] at h2
      simp only [map_mul, h3] at h2
      simp only [hj] at h2
      exact h2
    simp only [dd, ThetaConnection, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, mul_add, add_mul,
      Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine (add_comm _ _).trans ?_
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_left_comm, h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun r _ => by ring
  have hδ : ∃ r, z.β (M.ab (M.b r)) ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨v, hv1, hv2⟩ := hP.2.2.2.1 (fun _ => 1)
    have h1 := hv v hv1
    simp only [dd, hn, expSeries_zero₅, sub_self, mul_zero, Finset.sum_const_zero] at h1
    have h2 := eigensection_derivative_es (z.β (M.ab v))
    rw [sub_eq_zero.mp h1.symm] at h2
    have h3 := congrFun (hi (M.ab v) (by simpa using h2.symm)) ⟨0, by show 0 < M.d + 1 + M.e; omega⟩
    rw [hv2] at h3
    exact one_ne_zero h3
  obtain ⟨x, w, hE0⟩ := h0 hp M.d M.e M.R act c up U M.T hB (M.d + 1) z.G (Function.Embedding.refl _)
  have hE1 : EigBasis p z.β z.T x w := by
    have e : beta p z.G.io (fun j => z.G.θ (Function.Embedding.refl _ j)) c = z.β := eβ
    rwa [e] at hE0
  obtain ⟨x', w', i0, hs, e0, e1, e2⟩ := adapted_basis_auxiliary_lemma hc hL3 hH hδ hE1.1
  have hle : H1 ≤ act.G := hSen.2.1.trans hGal.1.2
  refine ⟨hc, hi, ⟨x', w', i0, hS z.G.CC z.G.io M.h M.R _ _ _ _ z.G.io_norm hβ hs, e0, e1, e2⟩, hv, H1,
    ⟨hSen.1, hle.trans hG.2.1, fun σ hσ => hG.2.2.1 σ (hle hσ), fun σ hσ => hG.2.2.2 σ (hle hσ)⟩,
    fun σ u hu hσ y => ?_⟩
  have := (hE1.2.2.2.2 y).2.2.1
  have := (hE1.2.2.2.2 (z.G.io (chi p u) * σ y)).2.2.1
  refine eigensectionClass_trans σ hσ.1 (by rw [z.G.io_norm, norm_chi_eq_one]) (fun a => ?_) hc (U := jz.mapMatrix (U u))
    (V := jz.mapMatrix ((U u⁻¹).map (openActionSubst p act u))) ?_ (fun i k => ?_) ?_ y
  · obtain ⟨v, hv1, rfl⟩ := hP.2.2.2.1 a
    exact ⟨_, cyclotomic_mul_aut_beta_ab_atEveryPrime z hG ⟨u, hP.1 (hle hu)⟩ (hle hu) hσ hv1⟩
  · rw [← map_mul, ← hGal.2.2.1 u (hSen.2.1 hu) u⁻¹ (H0.inv_mem (hSen.2.1 hu)), mul_inv_cancel, hGal.2.1, map_one]
  · show Hol z.β (jz (U u i k))
    rw [hjz]
    refine (hon (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (U u i k)) fun r hr => ?_).1
    rw [← rankOneBaseCp_iota_eq_zc]
    exact AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.map_padicInt_mem_tateAlgebra (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).1 hr.2.1 _
  · have h1 := congrArg j.mapMatrix ((hSen.2.2.2.2.2 t u0 hL).1 u hu)
    have hA' := hA M.d M.e act c up hB.1 z.G.CC z.G.io z.G.θ σ u (hle hu) hσ.2.1 hσ.2.2
    rw [eβ] at hA'
    rw [map_mul, map_add, map_mul] at h1
    have e1 : j.mapMatrix (cocycleOverPadicComplex p U u) = jz.mapMatrix (U u) := by
      rw [cocycleOverPadicComplex, rankOneBaseCp_iota_eq_zc]
      rfl
    have e2 : j.mapMatrix M.T = z.T := Matrix.ext fun i k => hj _
    have e3 : j.mapMatrix (M.T.map (semilinearSeriesAction₂ p act u)) = z.T.map (rescaleMapHom σ (z.G.io (chi p u))) :=
      Matrix.ext fun i k => (hj _).trans (hA' _).symm
    have e4 : j.mapMatrix ((cocycleOverPadicComplex p U u).map (senDerivation₂ p M.d M.e c t)) =
        (jz.mapMatrix (U u)).map fun f => PowerSeries.X * derivative (R := z.G.CC) f := by
      rw [← e1]
      exact Matrix.ext fun i k => (hj _).trans ((hE' _).trans (by rw [← hj]; rfl))
    rwa [e1, e2, e3, e4] at h1

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ch

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ch
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem exists_arithmeticForm_torsor_cocycle_atEveryPrime (hEx : MarkedGroupDataExistAtEveryPrime p) (hAr : ArithmeticFormsExistDense p) (hR : GaussFieldAbelConverse.RestrictionStatement) (hX1 : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariantsAtEveryPrime) (z : PtAtEveryPrime M)
    (hc : holomorphicClosureProperties z.β) (hi : ∀ a, z.β a = 0 → a = 0) {c0 : ℝ} (c00 : 0 < c0) (hl : ∀ a, c0 * ‖a‖ ≤ ‖z.β a‖)
    (y : z.G.CC) (U0 : Subgroup (padicInertiaSubgroup p)) (hU0 : IsOpen (U0 : Set (padicInertiaSubgroup p))) {ε : ℝ} (ε0 : 0 < ε)
    (hy : ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U0 → z.G.IsIsometricAutomorphismOver σ u → ‖z.G.io (chi p u) * σ y - y‖ < ε →
      Eqv z.β y (z.G.io (chi p u) * σ y)) :
    ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
      (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL)) (res : isometricAutFixing A.H →* A.U) (ρ : GaussFieldAbelConverse.Rep A.U M.h) (P : isometricAutFixing A.H → M.B),
      A.io = z.G.io ∧ A.U ≤ U0 ∧ A.U ≤ X.H0 ∧ GaussFieldAbelConverse.IsRes A res ∧ (∀ a, Continuous fun u : A.U => ρ u a) ∧ GaussFieldAbelConverse.Clean ρ ∧
      GaussFieldAbelConverse.Coc A res ρ P ∧ (∀ τ : isometricAutFixing L, P (GaussFieldAbelConverse.inc A τ) = z.P y (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ)) ∧
      (∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y)) ∧
      ∀ (u : A.U) (u' : X.H0), (u' : padicInertiaSubgroup p) = u → ∀ v ∈ M.V, X.ρ u' v ∈ M.V ∧ ρ u (M.ab v) = M.ab (X.ρ u' v) := by
  obtain ⟨-, act, c, up, U, hP, -, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨L, x0, F, hL, A, hio, hU, hn⟩ := hAr _ z.G (U0 ⊓ act.G ⊓ cyclotomicNearOneSubgroup (ε / (‖y‖ + 1)) (by positivity))
    ((hU0.inter act.G_open).inter (isOpen_cyclotomicNearOneSubgroup _ _)) {y} ε ε0
  obtain ⟨ya, hya, hyd⟩ := hn y (Finset.mem_singleton_self y)
  obtain ⟨⟨res, hres⟩, -, -, hden, hrs⟩ := hR p z.G.CC (z.G.ext hL) A
  obtain ⟨-, hker, -, -, hcont, -⟩ := hrs res hres
  have hm : ∀ u : A.U, (u : padicInertiaSubgroup p) ∈ U0 ⊓ act.G ⊓ cyclotomicNearOneSubgroup (ε / (‖y‖ + 1)) (by positivity) := fun u => hU ▸ u.2
  obtain ⟨ρ, hρ⟩ := exists_rep_toV_eq_act act hB.1.1 A.U fun u hu => (hm ⟨u, hu⟩).1.2
  have hov : ∀ σ : isometricAutFixing A.H, z.G.IsIsometricAutomorphismOver σ.1 (res σ : padicInertiaSubgroup p) := fun σ =>
    ⟨σ.2.1, fun a => by have := hres σ a; rwa [hio] at this,
      fun k => σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_H0_le A (GaussFieldAbelConverse.GaloisRestriction.re_y_H0 A k))⟩
  have hab : ∀ (u : A.U) (u' : X.H0), (u' : padicInertiaSubgroup p) = u → ∀ v ∈ M.V,
      X.ρ u' v ∈ M.V ∧ ρ u (M.ab v) = M.ab (X.ρ u' v) := fun u u' e v hv =>
    ⟨(hP.2.1 u' (e ▸ (hm u).1.2) v).mpr hv, toV_inj (by
      rw [hρ, ← e]
      exact funext fun i => (hP.2.2.2.2 u' (e ▸ (hm u).1.2) v hv i).symm)⟩
  have hβ : ∀ (σ : isometricAutFixing A.H) a, z.β (ρ (res σ) a) = z.G.io (chi p (res σ : padicInertiaSubgroup p)) * σ.1 (z.β a) := by
    intro σ a
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    rw [(hab (res σ) ⟨_, hP.1 (hm _).1.2⟩ rfl v hv).2]
    exact (cyclotomic_mul_aut_beta_ab_atEveryPrime z hG ⟨_, hP.1 (hm _).1.2⟩ (hm _).1.2 (hov σ) hv).symm
  have hE : ∀ σ : isometricAutFixing A.H, ∃ a, z.β a = z.G.io (chi p (res σ : padicInertiaSubgroup p)) * σ.1 y - y := fun σ => by
    obtain ⟨a, ha⟩ := hy σ.1 _ (hm _).1.1 (hov σ) (norm_chi_mul_map_sub_lt σ.2.1 (σ.2.2 ya hya) ε0 hyd (hm _).2)
    exact ⟨a, by rw [ha]; ring⟩
  choose P hPP using hE
  have hcoc : ∀ σ τ : isometricAutFixing A.H, P (σ * τ) = P σ + ρ (res σ) (P τ) := fun σ τ => eq_of_beta_eq hc hi (by
    rw [hc.add, hβ, hPP, hPP, hPP, map_mul res, map_sub, map_mul σ.1, (hov σ).2.1, smul_chi_eq_chi]
    simp only [Subgroup.coe_mul, chi_map_mul, map_mul]
    change _ * σ.1 (τ.1 y) - y = _
    ring)
  have hinc : ∀ τ : isometricAutFixing L, z.β (P (GaussFieldAbelConverse.inc A τ)) = τ.1 y - y := fun τ => by
    rw [hPP, (hker (GaussFieldAbelConverse.inc A τ)).mpr τ.2.2]
    simp only [OneMemClass.coe_one, chi_map_one, map_one, one_mul]
    rfl
  have hEq : ∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y) := fun τ => ⟨_, by rw [hinc τ]; ring⟩
  refine ⟨L, x0, F, hL, A, res, ρ, P, hio, fun u hu => (hm ⟨u, hu⟩).1.1, fun u hu => hP.1 (hm ⟨u, hu⟩).1.2, hres,
    fun a => ?_, fun V hV a ha => ?_, ⟨hcoc, fun i k => ?_⟩,
    fun τ => eq_of_beta_eq hc hi ((hinc τ).trans (beta_PP_eq_sub (σ := fixingAutInclusion₂ (baseField_le_of_genOver hL) τ) (hEq τ)).symm), hEq, hab⟩
  · refine continuous_pi fun i => continuous_induced_rng.mpr ?_
    have h1 := (continuous_apply i).comp ((hB.1.2.1 (toV p a)).comp (continuous_subtype_val (p := (· ∈ A.U))))
    exact h1.congr fun u => (congrFun (hρ u a) i).symm
  · refine hi a (((hX1 p z.G.CC (z.G.ext hL) A res (two_le_prime_of_freeGroup_atEveryPrime X) hres).2.2 V hV).1 1 _ one_ne_zero fun σ hσ => ?_)
    have h1 := hβ σ a
    rw [ha _ hσ] at h1
    rw [zpow_one]
    exact h1.symm
  · have p0 : (0 : ℝ) < c0 * (p : ℝ) ^ (-(k : ℤ)) :=
      mul_pos c00 (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp (hden ▸ Set.mem_univ y) _ p0
    obtain ⟨T, hT, e⟩ := hcont _ (isOpen_cyclotomicNearOneSubgroup (c0 * (p : ℝ) ^ (-(k : ℤ)) / (‖y‖ + 1)) (by positivity))
    classical
    refine ⟨insert a T, fun s hs => (Finset.mem_insert.mp hs).elim (fun e => e ▸ ha) (hT s), fun σ τ hστ => ?_⟩
    have h0 : ∀ s ∈ insert a T, (σ⁻¹ * τ).1 s = s := fun s hs => by
      change σ.1.symm (τ.1 s) = s
      rw [← hστ s hs, RingEquiv.symm_apply_apply]
    have h1 := norm_chi_mul_map_sub_lt (σ⁻¹ * τ).2.1 (h0 a (Finset.mem_insert_self _ _)) p0 (by rwa [← dist_eq_norm])
      (e _ fun s hs => h0 s (Finset.mem_insert_of_mem hs))
    rw [← hPP] at h1
    have h2 := pow_dvd_apply_of_norm_le (le_of_mul_le_mul_left ((hl _).trans h1.le) c00)
    choose t ht using h2
    have h3 := hcoc σ (σ⁻¹ * τ)
    rw [mul_inv_cancel_left, show P (σ⁻¹ * τ) = (p : ℤ_[p]) ^ k • t from funext ht, map_smul] at h3
    have h5 : PadicInt.toZModPow k ((p : ℤ_[p]) ^ k) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact Ideal.mem_span_singleton_self _
    simp only [h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, h5, zero_mul, add_zero]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ch

end
