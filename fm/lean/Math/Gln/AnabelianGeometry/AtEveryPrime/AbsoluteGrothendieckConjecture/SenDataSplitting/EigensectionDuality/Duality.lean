import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionDuality.Duality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Relator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionDuality.DifferentialEquation

namespace AbsoluteGrothendieck.W71.EigensectionDuality₂
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hol_restrictToSigmaHom_atEveryPrime (hFun : FunAuxiliaryStatement p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (f : padicIntMvPowerSeries p M.h) :
    Hol z.β (Du.restrictToSigmaHomAtEveryPrime z f) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hon⟩ := hFun z.G.CC z.G.io M.h z.β z.G.io_norm (Du.beta_lin_atEveryPrime z)
  rw [Du.restrictToSigmaHom_apply_atEveryPrime]
  refine (hon (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f) fun r hr => ?_).1
  rw [← rankOneBaseCp_iota_eq_zc]
  exact AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.map_padicInt_mem_tateAlgebra (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).1 hr.2.1 _

theorem ab_cusp_ne_zero_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V} (hM : MarkSys p α β y)
    (hCu : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y) (hP : M.Perfect) (c : Fin n) : M.ab (y c) ≠ 0 := fun h0 => by
  haveI : CompactSpace M.V :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ M.ex.1).isCompact
  obtain ⟨c', t, ht⟩ := hCu.1 c
  have h1 : (y c : X.F) ∈ AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc (y c : X.F) :=
    Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  rw [ht] at h1
  have h2 := hP _ (y c).2 ⟨c', t, h1.1⟩ h0
  refine AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_pow_ne p hM c 0 ?_
  rw [pow_zero, pow_one]
  exact Subtype.ext h2

theorem classDuality_of_classesOfPoint_atEveryPrime (hDA : DualityThetaCompatibilityAtEveryPrime p) (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hB : ProPSurfaceGroupDuality.BaseStatement)
    (hCo : ProPSurfaceGroupDuality.CompactSupportCohomologyCone) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) (hEx : GenusZeroDataExistAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p)
    (hCL : ClassesOfPointAtEveryPrime p) : ClassDualityAtEveryPrime p := by
  intro X M z g n α β y s u hM hCu hP hs hu
  have hrel := Du.relG_expSeriesUnit_eq_one_atEveryPrime z α β y s u hM hs hu
  obtain ⟨hl1, hl2⟩ := Du.exists_lift_and_lift_zero_eq_smul_rho_atEveryPrime hL hF hC hB hFun z α β y s u hM hs hu
  refine ⟨hrel, hl1, hl2, ?_⟩
  obtain ⟨⟨xs, ws, i0, hE, -, h0, h1⟩, ⟨c1, hc1, hinj⟩, hβ, -⟩ := hCL X M z
  obtain ⟨hops, -, -, -, -, -, hL3, -⟩ := hFun z.G.CC z.G.io M.h z.β z.G.io_norm hβ
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hβ
  have hc : holomorphicClosureProperties z.β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩
  obtain ⟨r0, hr0⟩ : ∃ r, es (z.β (M.ab (M.b r))) - 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    simp only [dd, hn, mul_zero, Finset.sum_const_zero] at h0
    exact PowerSeries.X_ne_zero h0.symm
  obtain ⟨N, hN, hd, hode⟩ := eigensectionForm_differential_equation_atEveryPrime hDA hEx hO hFun hL hF hC hB z α β y s u hM hCu hs hu r0 hr0
  obtain ⟨ψ, hψ, hrZ, hk⟩ := Du.foxMatrix_mul_rho_eq_zero_atEveryPrime hL hF hC M α β y hM
  have hst : ∀ t, s t = ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) := by
    intro t; rw [hs]; rcases t with i | i | i <;> rfl
  have hθu : ∀ t, Du.restrictToSigmaHomAtEveryPrime z (ψ (Sum.elim α (Sum.elim β y) t)) = u t := by
    intro t
    rw [hψ, Du.restrictToSigmaHom_th_atEveryPrime hFun, hu t, hst t]
    rfl
  obtain ⟨hρ, -, hBf⟩ := hB.1 (padicIntMvPowerSeries p M.h) (PowerSeries z.G.CC) (Du.restrictToSigmaHomAtEveryPrime z) g n
    (ψ ∘ Sum.elim α (Sum.elim β y)) u hrZ hθu
  let A : ProPSurfaceGroupDuality.Gen g n → Fin M.R → PowerSeries z.G.CC := fun t r => Du.restrictToSigmaHomAtEveryPrime z (M.D (s t) r)
  let G : Fin M.R → ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC := fun i t => Du.restrictToSigmaHomAtEveryPrime z (N i t)
  have hLift : ∀ k w, LiftAtEveryPrime p z s k w ↔ chainImage A k = w := fun k w => by
    simp only [LiftAtEveryPrime, funext_iff, chainImage, A, Du.restrictToSigmaHom_apply_atEveryPrime]
    exact forall_congr' fun r => eq_comm
  have hι : ∀ t, PowerSeries.rescale (-1 : z.G.CC) (u t : PowerSeries z.G.CC) =
      ((u t)⁻¹ : (PowerSeries z.G.CC)ˣ) := fun t => by
    rw [hu]
    exact rescale_neg_one_es _
  have hR : chainImage A (ProPSurfaceGroupDuality.rho u) = 0 := by
    funext r
    have q := congrArg (Du.restrictToSigmaHomAtEveryPrime z) (hk r)
    rw [map_sum, map_zero] at q
    rw [Pi.zero_apply, ← q, hρ]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, mul_comm, ← hst t]
    rfl
  have hG : ∀ i r, ∑ t, G i t * A t r = if i = r then 1 else 0 := fun i r => by
    have q := congrArg (Du.restrictToSigmaHomAtEveryPrime z) (hN i r)
    rw [map_sum, apply_ite (Du.restrictToSigmaHomAtEveryPrime z), map_one, map_zero] at q
    rw [← q]
    exact Finset.sum_congr rfl fun t _ => (map_mul _ _ _).symm
  have hcu : ∀ c, ProPSurfaceGroupDuality.bd u (ProPSurfaceGroupDuality.gx c) ≠ 0 := fun c => by
    rw [ProPSurfaceGroupDuality.bd, hu, hst]
    refine es_sub_one_ne_zero₂ fun q => ab_cusp_ne_zero_atEveryPrime hM hCu hP c ?_
    have q1 := hinj (M.ab (y c))
    rw [show z.β (M.ab (y c)) = 0 from q, norm_zero] at q1
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right q1 hc1)
  obtain ⟨a1, a2⟩ := eigensectionDuality_abs hF hB hCo hc hL3 u A G hrel hι (fun k q => hl2 k ((hLift k 0).mpr q)) hR hG hd hcu
    ⟨0, hM.1⟩ (fun i t => hol_restrictToSigmaHom_atEveryPrime hFun z _) (fun a b => by rw [hBf]; exact hol_restrictToSigmaHom_atEveryPrime hFun z _) hode hE.1 h0 h1
  have hY : ∀ x, ∀ w ∈ z.KY x, ∀ r, PowerSeries.constantCoeff (w r) = 0 := fun x w hw => by
    induction hw using Submodule.span_induction with
    | mem v hv => exact hv.2
    | zero => intro r; simp
    | add a b _ _ ha hb => intro r; rw [Pi.add_apply, map_add, ha, hb, add_zero]
    | smul a v _ hv => intro r; rw [Pi.smul_apply, PowerSeries.smul_eq_C_mul, map_mul, hv, mul_zero]
  exact ⟨fun _ _ w w' => PowerSeries.coeff 1 (sectionInducedForm u G w w'),
    fun x x' w hw w' hw' => ⟨fun k k' q q' => (a1 x x' w hw w' hw').1 k k' ((hLift _ _).mp q) ((hLift _ _).mp q'),
      (a1 x x' w hw w' hw').2⟩,
    fun x => ⟨(a2 x).1, (a2 x).2, fun w hw w' hw' => eigensectionDuality_F_iso u G (hY x w hw) (hY x w' hw')⟩⟩

end

end AbsoluteGrothendieck.W71.EigensectionDuality₂
