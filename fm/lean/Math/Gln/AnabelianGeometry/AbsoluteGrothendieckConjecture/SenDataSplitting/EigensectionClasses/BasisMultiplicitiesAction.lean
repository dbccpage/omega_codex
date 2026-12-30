import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointMapFoxDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.SemilinearMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.JetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.PinnedOperatorCommutation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X}

theorem three_le_prime_of_ctx₃ (X : Ctx p) : 3 ≤ p := by
  have h1 := X.hyp.1.1
  have h2 := (Fact.out : p.Prime).two_le
  omega

theorem rankOneBaseCp_iota_eq_zc : (rankOneBaseCp p).ι = GaussFieldAbelConverse.zc p := RingHom.ext GaussFieldAbelConverse.Ch.rankOneBaseCp_iota

theorem norm_chi_eq_one (u : padicAbsGaloisGroup p) : ‖chi p u‖ = 1 := by
  rw [chi, GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]
  exact PadicInt.norm_units _

theorem chi_map_mul (u v : padicAbsGaloisGroup p) : chi p (u * v) = chi p u * chi p v := by simp [chi]
theorem chi_map_one : chi p 1 = 1 := by simp [chi]
theorem smul_chi_eq_chi (u v : padicAbsGaloisGroup p) : u • chi p v = chi p v := by
  rw [chi, ← GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
  exact congrFun (PadicInt.denseRange_natCast.equalizer (g := fun a => galoisExtendCompletion u ((rankOneBaseCp p).ι a))
    ((galoisExtendCompletion_continuous u).comp (rankOneBaseCp p).ι_cont) (rankOneBaseCp p).ι_cont (funext fun n => by simp)) _

theorem ov_inv_of_ov {g : ℕ} {G : GaussField₂ p g} {σ : RingAut G.CC} {u : padicAbsGaloisGroup p} (h : G.IsIsometricAutomorphismOver σ u) : G.IsIsometricAutomorphismOver σ⁻¹ u⁻¹ := by
  refine ⟨fun a => ?_, fun a => ?_, fun k => ?_⟩
  · rw [← h.1 (σ⁻¹ a)]
    exact congrArg norm (σ.apply_symm_apply a)
  · refine σ.injective ((σ.apply_symm_apply _).trans ?_)
    rw [h.2.1]
    exact congrArg G.io (smul_inv_smul u a).symm
  · exact σ.injective ((σ.apply_symm_apply _).trans (h.2.2 k).symm)

theorem ov_one_of_mem_De {g : ℕ} (G : GaussField₂ p g) (δ : G.De) : G.IsIsometricAutomorphismOver δ.1 1 :=
  ⟨δ.2.1, fun a => (δ.2.2 _ (pointMap_io_mem_FF G a)).trans (congrArg G.io (one_smul (padicAbsGaloisGroup p) a).symm), fun k => δ.2.2 _ (theta_mem_baseField G k)⟩

theorem chi_mul_map_beta_ab₂ (z : Pt M) {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) {σ : RingAut z.G.CC} (u : X.H0)
    (hu : (u : padicInertiaSubgroup p) ∈ U) (h : z.G.IsIsometricAutomorphismOver σ (u : padicInertiaSubgroup p)) {v : X.F} (hv : v ∈ M.V) :
    z.G.io (chi p (u : padicInertiaSubgroup p)) * σ (z.β (M.ab v)) = z.β (M.ab (X.ρ u v)) := by
  simp only [Pt.β, map_sum, map_mul, h.2.1, h.2.2, hU.2.2.2 u hu v hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

open Classical in
theorem finrank_eig_le_finrank_eig_twist (hEx : GenusZeroDataExist p) (hF : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (h0 : FreeModuleSplittingOnSigma p) (hS : SplittingProperty p)
    (hD : EquivariantMapCommutesTheta p) (hA : Act_Cut p) (z : Pt M) :
    holomorphicClosureProperties z.β ∧ (∀ a, z.β a = 0 → a = 0) ∧
    (∃ x w i0, EigBasis p z.β z.T x w ∧ x i0 = 0 ∧ dd z.β (fun r => M.ab (M.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd z.β (fun r => M.ab (M.b r)) (w i) = 0) ∧
    (∀ v ∈ M.V, dd z.β (fun r => M.ab (M.b r)) (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab v)) - 1) ∧
    ∃ U, z.Grp U ∧ ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → ∀ y,
      Module.finrank z.G.CC (Eig z.β z.T y) ≤ Module.finrank z.G.CC (Eig z.β z.T (z.G.io (chi p u) * σ y)) := by
  have hp := three_le_prime_of_ctx₃ X
  obtain ⟨-, act, c, up, U, hP, hX, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, Pt.β, hcz]
  have hβ := point_beta_eq_sum_single₃ z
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
    exact ⟨_, chi_mul_map_beta_ab₂ z hG ⟨u, hP.1 (hle hu)⟩ (hle hu) hσ hv1⟩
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
end AbsoluteGrothendieck.W71.Ch
