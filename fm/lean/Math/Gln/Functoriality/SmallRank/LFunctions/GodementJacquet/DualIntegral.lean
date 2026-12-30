import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.LocalKernels
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.PrimalIntegral
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.FiniteTestData
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetArchimedean
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.GodementJacquetGlobal RankinSelbergTheory.E5
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.NumberFieldFlath (cA)
open AutomorphicRepresentationsGL.Loc (cp)
open LocalHarmonicAnalysis.Lr.Z (Mt PP un val_un_of_det_ne_zero measurable_un)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem box_cpt (v : Pl K) (R c : ℝ) (c0 : c ≠ 0) :
    IsCompact {x : GLv (Fin n) v | (∀ a b, ‖x.val a b‖ ≤ R) ∧ ‖x.val.det‖ = c} := by
  have e : IsEmbedding (Units.val : GLv (Fin n) v → Matrix (Fin n) (Fin n) (Fv K v)) :=
    Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA => (continuousAt_matrix_inv A (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((isUnit_iff_isUnit_det A).1 hA).ne_zero)).continuousWithinAt) fun u => by simp
  have k : IsCompact {x : LocalMatrix₄ K v n | (∀ a b, ‖x a b‖ ≤ R) ∧ ‖(of x).det‖ = c} :=
    (isCompact_closedBall (0 : LocalMatrix₄ K v n) |R|).of_isClosed_subset (IsClosed.inter (by
      change IsClosed {x : LocalMatrix₄ K v n | _}
      simp only [ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le (continuous_apply_apply a b).norm continuous_const)
      (isClosed_eq (Continuous.matrix_det continuous_id).norm continuous_const)) fun x hx => mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun a => (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun b =>
          (hx.1 a b).trans (le_abs_self R))
  exact e.isInducing.isCompact_preimage' k fun x hx =>
    ⟨GeneralLinearGroup.mkOfDetNeZero x fun z => c0 (by rw [← hx.2]; exact norm_eq_zero.2 z), rfl⟩
theorem prod_cpt (C : ∀ v : Pl K, Set (GLv (Fin n) v)) (S : Finset (Pl K)) (h : ∀ v ∈ S, IsCompact (C v)) :
    ∃ A : Set (GF K n), IsCompact A ∧ ∀ y, (∀ v ∈ S, cp v y ∈ C v) → (∀ v ∉ S, cp v y ∈ IntegralGLSubgroup v (Fin n)) → y ∈ A := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_, Loc.Kf_compact, fun y _ h => Loc.mem_Kf.2 fun v => h v (by simp)⟩
  | insert v S hv ih =>
    obtain ⟨A, a, b⟩ := ih fun u hu => h u (Finset.mem_insert_of_mem hu)
    refine ⟨_, ((h v (Finset.mem_insert_self _ _)).image (f := fun g => (finitePlaceEmbeddingGL v g : G K n).2)
      (continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v))).mul a, fun y p q => ⟨_, ⟨_, p v (Finset.mem_insert_self _ _), rfl⟩,
        ((finitePlaceEmbeddingGL v (cp v y) : G K n).2)⁻¹ * y, b _ (fun u hu => ?_) fun u hu => ?_, by simp⟩⟩
    · rw [map_mul, map_inv, Loc.localComponent_finiteEmbedding_of_ne₂ (ne_of_mem_of_not_mem hu hv), inv_one, one_mul]
      exact p u (Finset.mem_insert_of_mem hu)
    · by_cases e : u = v
      · subst e; rw [map_mul, map_inv, Loc.cp_jF_snd, inv_mul_cancel]; exact one_mem _
      · rw [map_mul, map_inv, Loc.localComponent_finiteEmbedding_of_ne₂ e, inv_one, one_mul]; exact q u (by simp [e, hu])
def w0 (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (y : GF K n) : ℂ :=
  (∏ v ∈ S, localMatrixFourierTransform v (Φv ω m v) (fun a b => (cp v y).val a.rev b.rev) *
      (((ω.loc v (GeneralLinearGroup.det (cp v y)))⁻¹ : ℂˣ) : ℂ)) * (if ∀ v ∉ S, cp v y ∈ IntegralGLSubgroup v (Fin n) then 1 else 0)
variable {ω : Hecke K} {S : Finset (Pl K)} {m : Pl K → ℕ}
theorem shell (hn : 0 < n) {v : Pl K} (h : 1 ≤ m v ∧ m v < localCharacterConductorExponent v (ω.loc v) ∧ localCharacterConductorExponent v (ω.loc v) ≤ 2 * m v) (x : GLv (Fin n) v)
    (z : localMatrixFourierTransform v (Φv ω m v) (fun a b => x.val a.rev b.rev) ≠ 0) :
    ‖x.val.det‖ = qv v ^ ((n : ℤ) * (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v)) := by
  rw [← (LocalMatrixFourier.deepCharacterFourierSupport_holds K v n _ _ hn h.1 (Hecke.loc_cont ω v) h.2.1 h.2.2 _ z).2, ← det_submatrix_equiv_self Fin.revPerm x.val]; rfl
theorem w0_int [MeasurableSpace (GF K n)] [BorelSpace (GF K n)] (μf : Measure (GF K n)) [IsFiniteMeasureOnCompacts μf] (hn : 0 < n)
    (h : ∀ v ∈ S, 1 ≤ m v ∧ m v < localCharacterConductorExponent v (ω.loc v) ∧ localCharacterConductorExponent v (ω.loc v) ≤ 2 * m v) : Integrable (w0 (n := n) ω S m) μf := by
  choose! R hR using fun v (hv : v ∈ S) => (hatSupp K v n (ω.loc v) (m v) (h v hv).1 (Hecke.loc_cont ω v)).2
  obtain ⟨A, a, b⟩ := prod_cpt (n := n) _ S fun v _ => box_cpt v (R v) _
    (zpow_pos (residueCard_pos₃ v) ((n : ℤ) * (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v))).ne'
  have c : Continuous fun y : GF K n => ∏ v ∈ S, localMatrixFourierTransform v (Φv ω m v) (fun a b => (cp v y).val a.rev b.rev) *
      (((ω.loc v (GeneralLinearGroup.det (cp v y)))⁻¹ : ℂˣ) : ℂ) := continuous_finsetProd _ fun v hv => by
    have c1 : Continuous fun y : GF K n => ω.loc v (GeneralLinearGroup.det (cp v y)) :=
      (Hecke.loc_cont ω v).comp (SymplecticTransfer.continuous_generalLinearGroup_det.comp (Loc.continuous_localComponent₂ v))
    have c2 : Continuous fun y : GF K n => (fun a b => (cp v y).val a.rev b.rev : LocalMatrix₄ K v n) := continuous_pi fun a =>
      continuous_pi fun b => (Units.continuous_val.comp (Loc.continuous_localComponent₂ v)).matrix_elem _ _
    exact ((hatSupp K v n (ω.loc v) (m v) (h v hv).1 (Hecke.loc_cont ω v)).1.comp c2).mul (Units.continuous_coe_inv.comp c1)
  have cl : IsClosed {y : GF K n | ∀ v ∉ S, cp v y ∈ IntegralGLSubgroup v (Fin n)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => integralGLSubgroup_compact.isClosed.preimage (Loc.continuous_localComponent₂ v)
  refine ((integrableOn_iff_integrable_of_support_subset (s := A) fun y hy => ?_).1
    ((c.continuousOn.integrableOn_compact a).mul_bdd (c := 1) (Measurable.ite cl.measurableSet measurable_const
      measurable_const).aestronglyMeasurable (.of_forall fun y => by split_ifs <;> simp)))
  have z := fun v hv => left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hy) v hv)
  exact b y (fun v hv => ⟨fun i j => by simpa using hR v hv _ (z v hv) i.rev j.rev, shell hn (h v hv) _ (z v hv)⟩)
    (by_contra fun e => right_ne_zero_of_mul hy (if_neg e))
theorem ker_D (hn : 0 < n) (h : ∀ v ∈ S, 1 ≤ m v ∧ m v < localCharacterConductorExponent v (ω.loc v) ∧ localCharacterConductorExponent v (ω.loc v) ≤ 2 * m v) (a : ArchimedeanGL₃ K n → ℂ)
    (t : ℂ) (g : G K n) : GodementJacquetGlobal.ker a (FiniteDualKernel ω S m t) S g =
      a g.1 * ((∏ v ∈ S, (qv v : ℂ) ^ (((n : ℤ) * (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v) : ℤ) * t)) * w0 ω S m g.2) := by
  rw [GodementJacquetGlobal.ker, w0, ← mul_assoc (∏ v ∈ S, _), ← Finset.prod_mul_distrib]
  by_cases p : InT S g
  · rw [if_pos p, if_pos (show ∀ v ∉ S, cp v g.2 ∈ IntegralGLSubgroup v (Fin n) from p), mul_one]
    refine congrArg _ (Finset.prod_congr rfl fun v hv => ?_)
    rw [FiniteDualKernel, if_pos hv, mul_comm]
    by_cases z : localMatrixFourierTransform v (Φv ω m v) (fun a b => (cA v g).val a.rev b.rev) = 0
    · rw [z, show localMatrixFourierTransform v (Φv ω m v) (fun a b => (cp v g.2).val a.rev b.rev) = 0 from z]; simp
    · rw [shell hn (h v hv) _ z, ← Real.rpow_intCast, Complex.ofReal_cpow (residueCard_pos₃ v).le, ← Complex.cpow_mul]
      · simp only [Complex.ofReal_intCast]; rfl
      all_goals simp [← Complex.ofReal_log (residueCard_pos₃ v).le, Real.pi_pos, Real.pi_pos.le]
  · rw [if_neg p, if_neg (show ¬ ∀ v ∉ S, cp v g.2 ∈ IntegralGLSubgroup v (Fin n) from p), mul_zero, mul_zero]
theorem dualArchimedeanKernel_mul_dX (ω : Hecke K) (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (s : ℂ) {x : ArchimedeanMatrixSpace K n} (y : GF K n)
    (h : (∀ w, (of (x.1 w)).det ≠ 0) ∧ ∀ w, (of (x.2 w)).det ≠ 0) :
    dualArchimedeanKernel ω P Q (((n : ℂ) + 1) / 2 - s) (eI x 1).1 * dX (x, y) = ZPd P Q s x * (((ω.χ (adelicDet (eI x 1)))⁻¹ : ℂˣ) : ℂ) := by
  generalize ht : ((n : ℂ) + 1) / 2 - s = t
  have e1 : archHat P Q (eI x (1 : GF K n)).1 = (∏ w, E1.hat volume (E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τR (P w)) (x.1 w)) *
      ∏ w, E1.hat volume (E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τC (Q w)) (x.2 w) :=
    congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => congrArg _ (val_un_of_det_ne_zero (h.1 w)))
      (Finset.prod_congr rfl fun w _ => congrArg _ (val_un_of_det_ne_zero (h.2 w)))
  have e2 : (E5.adI (eI x (1 : GF K n)).1 : ℂ) ^ t = (∏ w, (‖(of (x.1 w)).det‖ : ℂ) ^ t) * ∏ w, (‖(of (x.2 w)).det‖ : ℂ) ^ (2 * t) := by
    rw [E5.adI, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
      Lc.cpow_prod _ _ fun _ => by positivity, Lc.cpow_prod _ _ fun _ => by positivity]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => ?_) (Finset.prod_congr rfl fun w _ => ?_)
    · simp [eI, val_un_of_det_ne_zero (h.1 w)]
    · simp only [eI, GeneralLinearGroup.val_det_apply, val_un_of_det_ne_zero (h.2 w)]
      exact ofReal_pow_cpow₂ (norm_pos_iff.2 (h.2 w)) 2 t
  have e3 : ω.χ ((adelicDet (((eI x 1).1, 1) : G K n)).1, 1) = ω.χ (adelicDet (eI x 1)) := congrArg _ (Prod.ext rfl (map_one _).symm)
  have r : ∀ w, (‖(of (x.1 w)).det‖ : ℂ) ^ t * (‖(of (x.1 w)).det‖ : ℂ) ^ (-(n : ℂ)) =
      E1.om ℝ (1 - s - (n + 1) / 2) (of (x.1 w)).det := fun w => by
    rw [E1.om_apply₂, ← Complex.cpow_add _ _ (by simpa using h.1 w), ← ht]; congr 1; simp [LocalHarmonicAnalysis.Lr.dk]; ring
  have c : ∀ w, (‖(of (x.2 w)).det‖ : ℂ) ^ (2 * t) * (‖(of (x.2 w)).det‖ : ℂ) ^ (-(2 * n : ℂ)) =
      E1.om ℂ (1 - s - (n + 1) / 2) (of (x.2 w)).det := fun w => by
    rw [E1.om_apply₂, ← Complex.cpow_add _ _ (by simpa using h.2 w), ← ht]; congr 1; simp [LocalHarmonicAnalysis.Lr.dk]; ring
  rw [dualArchimedeanKernel, e1, e2, e3]
  simp only [ZPd, E1.zk, dX, ← r, ← c, Finset.prod_mul_distrib]; ring
theorem heckeCharacter_detA_eId (ω : Hecke K) (x : ArchimedeanMatrixSpace K n) (y : GF K n) : (ω.χ (adelicDet (eId x y)) : ℂ) =
    (((ω.χ (adelicDet (eI x 1)))⁻¹ : ℂˣ) : ℂ) * ω.χ (1, GeneralLinearGroup.det y) := by
  rw [show eId x y = adelicOuterInvolution (eI x 1) * (1, y) by simp [eId, eI, adelicOuterInvolution], adelicDet_mul, adelicDet_adelicOuterInvolution, map_mul, map_inv, Units.val_mul,
    show adelicDet ((1, y) : G K n) = (1, GeneralLinearGroup.det y) by simp [adelicDet]; exact ⟨rfl, rfl⟩]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem dualBase : DualBase := by
  intro K _ _ n _ _ μ μf c hμ hμf c0 H ω S m P Q s cΦ φ C hn hω hm cφ hC iZ
  have : SigmaFinite μf := Measure.IsHaarMeasure.sigmaFinite μf
  have : SigmaFinite (E5.μI (K := K) (n := n)) := Measure.IsAddHaarMeasure.sigmaFinite _
  generalize hE : ∏ v ∈ S, (qv v : ℂ) ^ (((n : ℤ) * (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v) : ℤ) * (((n : ℂ) + 1) / 2 - s)) = E
  have ae : ∀ᵐ p ∂(E5.μI.prod μf), (∀ w, (of (p.1.1 w)).det ≠ 0) ∧ ∀ w, (of (p.1.2 w)).det ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_det (K := K) (n := n))
  have k : ∀ᵐ p ∂(E5.μI.prod μf), GodementJacquetGlobal.ker (fun g => cΦ * dualArchimedeanKernel ω P Q (((n : ℂ) + 1) / 2 - s) g)
      (FiniteDualKernel ω S m (((n : ℂ) + 1) / 2 - s)) S (eX p) * dX p =
      cΦ * E * (ZPd P Q s p.1 * (((ω.χ (adelicDet (eI p.1 1)))⁻¹ : ℂˣ) : ℂ) * w0 ω S m p.2) := ae.mono fun p hp => by
    rw [ker_D hn hm, hE, ← dualArchimedeanKernel_mul_dX ω P Q s p.2 hp]
    change cΦ * dualArchimedeanKernel ω P Q _ (eI p.1 1).1 * (E * w0 ω S m p.2) * dX (p.1, p.2) = _
    ring
  have i0 : Integrable (fun p : ArchimedeanMatrixSpace K n × GF K n => ZPd P Q s p.1 * (((ω.χ (adelicDet (eI p.1 1)))⁻¹ : ℂˣ) : ℂ) * w0 ω S m p.2)
      (E5.μI.prod μf) := (iZ.mul_bdd (c := 1) ((Units.continuous_coe_inv.comp (ω.cont.comp AutomorphicRepresentationsGL.continuous_adelicDet)).measurable.comp
        (measurable_eI_left 1)).aestronglyMeasurable (.of_forall fun x => by simp [hω])).mul_prod (w0_int μf hn hm)
  refine ⟨(H _).1.2 ((i0.const_mul _).congr (k.mono fun _ h => h.symm)), ?_⟩
  have mX : Measurable fun p : ArchimedeanMatrixSpace K n × GF K n => eX p := by
    have : (fun p : ArchimedeanMatrixSpace K n × GF K n => eX p) = fun p => eI p.1 1 * (1, p.2) := funext fun p => by simp [eI, eX]
    rw [this]
    exact ((measurable_eI_left 1).comp measurable_fst).mul ((Continuous.prodMk_right 1).measurable.comp measurable_snd)
  have i1 := i0.mul_bdd ((cφ.comp AutomorphicRepresentationsGL.continuous_adelicOuterInvolution).measurable.comp mX).aestronglyMeasurable (.of_forall fun p => hC _)
  rw [(H _).2, integral_congr_ae (g := fun p => cΦ * E * (ZPd P Q s p.1 * (((ω.χ (adelicDet (eI p.1 1)))⁻¹ : ℂˣ) : ℂ) *
    w0 ω S m p.2 * φ (adelicOuterInvolution (eX p)))) (k.mono fun p hp => by beta_reduce; rw [mul_right_comm, hp]; ring), integral_const_mul]
  refine (congrArg (fun z => c * (cΦ * E * z)) ((integral_prod_symm _ i1).trans (integral_congr_ae (g := fun y => wd ω S m y *
    ∫ x, ZPd P Q s x * (φ (eId x (starGL y)) * ω.χ (adelicDet (eId x (starGL y)))) ∂E5.μI) (.of_forall fun y => ?_)))).trans (by ring)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [heckeCharacter_detA_eId, show wd ω S m y = w0 ω S m y * (((ω.χ (1, GeneralLinearGroup.det (starGL y)))⁻¹ : ℂˣ) : ℂ) from rfl]
  change _ * φ (eId x (starGL y)) = _
  simp only [Units.val_inv_eq_inv_val]
  field_simp
end RankinSelbergTheory.GodementJacquetArchimedean
