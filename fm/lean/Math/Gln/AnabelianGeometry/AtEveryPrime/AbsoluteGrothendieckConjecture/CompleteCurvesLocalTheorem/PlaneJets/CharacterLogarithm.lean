import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneJets.CharacterLogarithm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.PlaneLattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.DiscApproximation

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.PlaneJets
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ Matrix
open AbsoluteGrothendieck.ConstantClassPlane hiding SrcAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (SrcAtEveryPrime)
open AbsoluteGrothendieck.L0 (chi beta toV)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

def planeLambdaCoeffAtEveryPrime : s.G.CC := ∑ l : Fin M.e, s.G.θ (Fin.natAdd (M.d + 1) l) * s.S.vr' (Fin.cast s.O.he.symm l) *
  s.G.io (∑ i : Fin (M.d + 1 + M.e), M.lam i * s.up l (Pi.single i 1))

theorem smul_io_eq_io_res_smul_atEveryPrime (σ : s.Γ) (a : ℂ_[p]) : σ • s.G.io a = s.G.io (s.O.res σ • a) := by
  rw [← s.io_eq, s.O.io_equiv]

theorem planeLambdaCoeff_mem_FF_atEveryPrime : planeLambdaCoeffAtEveryPrime s ∈ s.G.FF := s.G.FF.sum_mem fun _ _ => s.G.FF.mul_mem (s.G.FF.mul_mem
  (W71.Ch.theta_mem_baseField s.G _) (s.hF ▸ s.S.C_le_F' (s.S.K'_le_C (s.S.vr'_mem _)))) (W71.Ch.pointMap_io_mem_FF s.G _)

theorem smul_planeLambdaCoeff_eq_self_atEveryPrime {σ : s.Γ} (h : ∀ l : Fin M.e, s.O.res σ • (∑ i, M.lam i * s.up l (Pi.single i 1)) =
    ∑ i, M.lam i * s.up l (Pi.single i 1)) : σ • planeLambdaCoeffAtEveryPrime s = planeLambdaCoeffAtEveryPrime s := by
  simp only [planeLambdaCoeffAtEveryPrime, Finset.smul_sum (r := σ), smul_mul', s.θ_fix, smul_io_eq_io_res_smul_atEveryPrime, h, s.S.K'_fix σ _ (s.S.vr'_mem _)]

theorem onP_log_eq_atEveryPrime (i : Fin M.h) : s.onP (logOneAddX₂ p i) =
    kC (s.β (Pi.single i 1)) * PowerSeries.X + kC (s.γ (Pi.single i 1)) * PowerSeries.C PowerSeries.X := by
  have h := op_J_log s.G.io (fun i : Fin M.h => s.β (Pi.single i 1)) (fun i => s.γ (Pi.single i 1)) i
  rw [op_J_apply] at h
  rw [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.onP, toPl_eq_opPsi]
  refine (congrArg opPsi h).trans ?_
  rw [opL, map_add, map_mul, map_mul, op_psi_C, op_psi_C, toPlane_X_zero, opPsi_X_one]

theorem onP_lg_eq_planeLambdaCoeff_atEveryPrime (ho : s.OnP) : s.onP (OpenSubgroupModule.lg p M.lam) = kC (planeLambdaCoeffAtEveryPrime s) * PowerSeries.C PowerSeries.X := by
  obtain ⟨j, hj, hjC⟩ := ho.1
  have h0 := s.gal.2.2.2.2.1.1
  have h1 : ∑ i, s.G.io (M.lam i) * s.β (Pi.single i 1) = 0 := by
    simp only [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.β, beta, W71.Sn.toV_single_one₂, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have := congrArg (fun x => s.G.θ (Fin.castAdd M.e l) * s.G.io x) (h0 l)
    simp only [map_sum, map_mul, Finset.mul_sum, map_zero, mul_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ i, s.G.io (M.lam i) * s.γ (Pi.single i 1) = planeLambdaCoeffAtEveryPrime s := by
    simp only [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.γ, planeLambdaCoeffAtEveryPrime, W71.Sn.toV_single_one₂, Finset.mul_sum, map_sum, map_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← hj, OpenSubgroupModule.lg, map_sum]
  simp only [map_mul, hjC]
  simp only [hj, onP_log_eq_atEveryPrime, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp only [← map_mul, ← map_sum, h1, h2, map_zero, zero_mul, zero_add]

theorem padicLogLimit_chi_mul_atEveryPrime (hp : 2 ≤ p) {σ τ : padicInertiaSubgroup p} (h : isOneModPow p 1 (inertiaCyclotomicCharVal p σ)) (h' : isOneModPow p 1 (inertiaCyclotomicCharVal p τ)) :
    padicLogLimit p (chi p ((σ * τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) =
      padicLogLimit p (chi p (σ : padicAbsGaloisGroup p)) + σ • padicLogLimit p (chi p (τ : padicAbsGaloisGroup p)) := by
  have e : σ • chi p (τ : padicAbsGaloisGroup p) = chi p (τ : padicAbsGaloisGroup p) :=
    padicAbsGalois_smul_algebraMap (σ : padicAbsGaloisGroup p) ((padicCyclotomicChar (τ : padicAbsGaloisGroup p) : ℤ_[p]) : ℚ_[p])
  rw [padicLogLimit_smul_atEveryPrime hp σ (norm_chi_sub_one_le_inv_prime h'), e, ← padicLogLimit_mul_atEveryPrime hp _ _ (norm_chi_sub_one_le_inv_prime h) (norm_chi_sub_one_le_inv_prime h')]
  simp only [chi, Subgroup.coe_mul, map_mul, Units.val_mul]

theorem sum_U_mul_th_sub_one_atEveryPrime {u : padicInertiaSubgroup p} (hu : u ∈ s.act.G) (r : Fin M.R) :
    ∑ l, s.U u l r * (th p (s.δ l) - 1) = openActionSubst p s.act u (th p (s.δ r) - 1) := by
  classical
  have hσ : ((⟨u, s.pair.1 hu⟩ : X.H0) : padicInertiaSubgroup p) ∈ s.act.G := hu
  have hv : X.ρ ⟨u, s.pair.1 hu⟩ (M.b r) ∈ M.V := (s.pair.2.1 _ hσ _).mpr (M.b r).2
  have h1 := W71.Ch.dZ_foxDerivative_eq_th_sub_one M.ex.2.1 s.pair.2.2.1 s.fox.1 s.fox.2.1 s.fox.2.2.2.1 ⟨_, hv⟩
  have h2 : M.D (X.ρ ⟨u, s.pair.1 hu⟩ (M.b r)) = auxiliaryActionDatum p s.act s.U u (M.D (M.b r)) :=
    s.fox.2.2.2.2 _ hσ _ (M.b r).2
  have h3 : M.D (M.b r) = Pi.single r 1 := s.fox.2.1 r
  have h4 : (fun l => openActionSubst p s.act u ((Pi.single r 1 : Fin M.R → padicIntMvPowerSeries p M.h) l)) = Pi.single r 1 := by
    funext l
    by_cases h : l = r
    · subst h; simp [OpenGroupFoxCalculus.openActionSubst_map_one]
    · simp [h, OpenGroupFoxCalculus.openActionSubst_map_zero]
  simp only at h1
  rw [h2, h3, auxiliaryActionDatum, h4, Matrix.mulVec_single_one, OpenGroupFoxCalculus.binomialMonomial_action_eq_openActionSubst s.pair _ hσ (M.b r).2] at h1
  rw [OpenGroupFoxCalculus.openActionSubst_eq_galoisSubstRingHom, map_sub, map_one, ← OpenGroupFoxCalculus.openActionSubst_eq_galoisSubstRingHom]
  exact h1

def cjDAtEveryPrime (r : Fin M.R) : IteratedPowerSeries s.G.CC := ex (s.β (s.δ r)) (s.γ (s.δ r)) - 1

theorem dP_eq_dotProduct_atEveryPrime (v : Fin M.R → IteratedPowerSeries s.G.CC) : dP s.β s.γ s.δ v = v ⬝ᵥ cjDAtEveryPrime s := rfl

theorem U_mulVec_a2_dotProduct_atEveryPrime (ho : s.OnP) (σ : s.Γ) (v : Fin M.R → IteratedPowerSeries s.G.CC) :
    ((s.U (s.O.res σ)).map s.iwasawaToPlane *ᵥ fun r => s.a2 σ (v r)) ⬝ᵥ cjDAtEveryPrime s = s.a2 σ (v ⬝ᵥ cjDAtEveryPrime s) := by
  obtain ⟨j, hj, -⟩ := ho.1
  let jz := j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))
  have hz : ∀ f, s.iwasawaToPlane f = jz f := fun f => (hj _).symm
  have hd : ∀ r, cjDAtEveryPrime s r = jz (th p (s.δ r) - 1) := fun r => by rw [map_sub, map_one, ← hz, ho.2.1]; rfl
  have h1 : ∀ r, ∑ l, jz (s.U (s.O.res σ) l r) * cjDAtEveryPrime s l = s.a2 σ (cjDAtEveryPrime s r) := fun r => by
    rw [hd, ← hz, ← ho.2.2.2.2.2.2.1, ← sum_U_mul_th_sub_one_atEveryPrime s (s.O.res_mem σ), hz, map_sum]
    simp only [map_mul, hd]
  simp only [dotProduct, mulVec, map_sum, map_mul, ← h1, Finset.mul_sum, Finset.sum_mul, Matrix.map_apply, hz]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem iwasawaToPlane_D_dotProduct_eq_zero_atEveryPrime (ho : s.OnP) {y : X.F} (hV : y ∈ M.V) (hy : M.ab y = 0) :
    (fun r => s.iwasawaToPlane (M.D y r)) ⬝ᵥ cjDAtEveryPrime s = 0 := by
  obtain ⟨j, hj, -⟩ := ho.1
  let jz := j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))
  have hz : ∀ f, s.iwasawaToPlane f = jz f := fun f => (hj _).symm
  have h1 := congrArg jz (W71.Ch.dZ_foxDerivative_eq_th_sub_one M.ex.2.1 s.pair.2.2.1 s.fox.1 s.fox.2.1 s.fox.2.2.2.1 ⟨y, hV⟩)
  have h0 : jz (th p 0) = 1 := by
    rw [← hz, ho.2.1]; simp [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.β, ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.γ, beta, show toV p (0 : M.B) = 0 from funext fun _ => rfl, ex_zero]
  simp only [hy, map_sub, h0, map_one, sub_self] at h1
  simp only [dotProduct, cjDAtEveryPrime, ← ho.2.1, hz]
  simpa only [AbsoluteGrothendieck.L0.dZ, map_sum, map_mul, map_sub, map_one, map_zero, ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.δ] using h1

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.PlaneJets
