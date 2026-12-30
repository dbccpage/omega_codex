import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.LocalKernels
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.StabilityStatements
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetArchimedean
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.GodementJacquetGlobal RankinSelbergTheory.E5
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.NumberFieldFlath (cA)
open LocalHarmonicAnalysis.Lr.Z (Mt PP un val_un_of_det_ne_zero measurable_un)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem continuous_heckeCharacter_detA (ω : Hecke K) : Continuous fun g : G K n => (ω.χ (adelicDet g) : ℂ) :=
  Units.continuous_val.comp (ω.cont.comp AutomorphicRepresentationsGL.continuous_adelicDet)
theorem continuous_aP_inf_mat (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) : Continuous fun g : G K n => aP P Q (inf (mat g)) := by
  obtain ⟨a, ha⟩ := GodementJacquetTestFunction₂.exists_schwartzMap_eq_aP P Q
  rw [← ha]
  exact a.continuous.comp (continuous_pi fun i => ((continuous_apply i).comp mat_cont).fst)
theorem ent_cont (v : Pl K) (a b : Fin n) : Continuous fun g : G K n => (cA v g).val a b :=
  (Units.continuous_val.comp (continuous_localComponent₅ v)).matrix_elem a b
theorem isClosed_setOf_isCongruentOneMatrix_cA (v : Pl K) (m : ℕ) : IsClosed {g : G K n | IsCongruentOneMatrix v m fun a b => (cA v g).val a b} := by
  simp only [IsCongruentOneMatrix, ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le ((ent_cont v a b).sub continuous_const).norm continuous_const
theorem stability_adI_eq_adI (g : ArchimedeanGL₃ K n) : E5.adI g = RankinSelbergTheory.adI g := by simp [E5.adI, RankinSelbergTheory.adI, ad, abI, adelicDet]
theorem measurable_local_testFunction_comp (ω : Hecke K) (m : Pl K → ℕ) (v : Pl K) :
    Measurable fun g : G K n => Φv ω m v fun a b => ev v (fin (mat g) (a, b)) := by
  have : (fun g : G K n => Φv ω m v fun a b => ev v (fin (mat g) (a, b))) = fun g => if IsCongruentOneMatrix v (m v) (fun a b => (cA v g).val a b)
      then (((ω.loc v (GeneralLinearGroup.det (cA v g)))⁻¹ : ℂˣ) : ℂ) else 0 := funext fun g => by
    have d : dU (fun a b => (cA v g).val a b) = GeneralLinearGroup.det (cA v g) := by
      rw [dU, dif_pos (by convert (cA v g).det_ne_zero using 2; rfl)]; exact Units.ext rfl
    rw [← d]; simp only [fin_mat, Φv, DetCharCongruenceIndicator]; congr
  rw [this]
  have c : Continuous fun g : G K n => ω.loc v (GeneralLinearGroup.det (cA v g)) :=
    (Hecke.loc_cont ω v).comp (SymplecticTransfer.continuous_generalLinearGroup_det.comp (continuous_localComponent₅ v))
  exact Measurable.ite (isClosed_setOf_isCongruentOneMatrix_cA v _).measurableSet (Units.continuous_coe_inv.comp c).measurable measurable_const
theorem int_cl (S : Finset (Pl K)) : IsClosed {g : G K n | ∀ v ∉ S, ∀ a b, ‖ev v (fin (mat g) (a, b))‖ ≤ 1} := by
  simp only [ofPred_forall, fin_mat]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_le (ent_cont v a b).norm continuous_const
theorem primalKernelsMeasurable_holds : PrimalKernelsMeasurable := by
  intro K _ _ n ω S m P Q s
  have c1 : Continuous fun g : ArchimedeanGL₃ K n => ((g, 1) : G K n) := Continuous.prodMk_left 1
  constructor
  · have e : ∀ g : ArchimedeanGL₃ K n, ((adelicDet ((g, 1) : G K n)).1, 1) = adelicDet ((g, 1) : G K n) := fun g => Prod.ext rfl (map_one _).symm
    unfold aK
    simp only [stability_adI_eq_adI, e]
    exact ((((continuous_aP_inf_mat P Q).comp c1).mul ((continuous_heckeCharacter_detA ω).comp c1)).mul (LocalIntegrandEulerProduct.cpow_cont s)).measurable
  · simp only [Φg, pureTensor₃, fP]
    exact (((continuous_aP_inf_mat P Q).measurable.mul ((Finset.measurable_prod _ fun v _ => measurable_local_testFunction_comp ω m v).mul
      (Measurable.ite (int_cl S).measurableSet measurable_const measurable_const))).mul
      (continuous_heckeCharacter_detA ω).measurable).mul ((Complex.measurable_ofReal.comp ad_cont.measurable).pow_const s)
theorem ker_S (a : ArchimedeanGL₃ K n → ℂ) (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (s : ℂ) (g : G K n) :
    ker a (FinitePrimalKernel ω S m s) S g = a g.1 * {y | inJ S m y}.indicator 1 g.2 := by
  have e : ∏ v ∈ S, FinitePrimalKernel ω S m s v (cA v g) = if ∀ v ∈ S, IsCongruentOneMatrix v (m v) (fun a b => (cA v g).val a b) then 1 else 0 := by
    rw [Finset.prod_congr rfl (g := fun v => if IsCongruentOneMatrix v (m v) (fun a b => (cA v g).val a b) then 1 else 0) fun v hv => by rw [FinitePrimalKernel, if_pos hv],
      Finset.prod_boole]
  rw [GodementJacquetGlobal.ker, e, indicator_apply]
  by_cases p : InT S g <;> by_cases q : ∀ v ∈ S, IsCongruentOneMatrix v (m v) (fun a b => (cA v g).val a b)
  · rw [if_pos p, if_pos q, if_pos (show g.2 ∈ {y | inJ S m y} from ⟨q, p⟩)]; rfl
  · rw [if_pos p, if_neg q, if_neg fun z : g.2 ∈ {y | inJ S m y} => q z.1]
  all_goals rw [if_neg p, if_neg fun z : g.2 ∈ {y | inJ S m y} => p z.2, mul_zero]
theorem ofReal_pow_cpow₂ {r : ℝ} (h : 0 < r) (k : ℕ) (s : ℂ) : ((r ^ k : ℝ) : ℂ) ^ s = (r : ℂ) ^ (k * s) := by
  rw [← Real.rpow_natCast, Complex.ofReal_cpow h.le, ← Complex.cpow_mul] <;> simp [← Complex.ofReal_log h.le, Real.pi_pos, Real.pi_pos.le]
theorem aK_mul_dX_eq (ω : Hecke K) (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (s : ℂ) {x : ArchimedeanMatrixSpace K n} (y : GF K n)
    (h : (∀ w, (of (x.1 w)).det ≠ 0) ∧ ∀ w, (of (x.2 w)).det ≠ 0) :
    aK ω P Q s (eI x 1).1 * dX (x, y) = ArchimedeanPrimalKernel P Q (s - ((n : ℂ) - 1) / 2) x * ω.χ (adelicDet (eI x 1)) := by
  have e1 : aP P Q (inf (mat (((eI x 1).1, 1) : G K n))) = (∏ w, E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τR (P w) (x.1 w)) * ∏ w, E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τC (Q w) (x.2 w) :=
    congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => congrArg _ (val_un_of_det_ne_zero (h.1 w)))
      (Finset.prod_congr rfl fun w _ => congrArg _ (val_un_of_det_ne_zero (h.2 w)))
  have e2 : (E5.adI (eI x (1 : GF K n)).1 : ℂ) ^ s = (∏ w, (‖(of (x.1 w)).det‖ : ℂ) ^ s) * ∏ w, (‖(of (x.2 w)).det‖ : ℂ) ^ (2 * s) := by
    rw [E5.adI, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
      Lc.cpow_prod _ _ fun _ => by positivity, Lc.cpow_prod _ _ fun _ => by positivity]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => ?_) (Finset.prod_congr rfl fun w _ => ?_)
    · simp [eI, val_un_of_det_ne_zero (h.1 w)]
    · simp only [eI, GeneralLinearGroup.val_det_apply, val_un_of_det_ne_zero (h.2 w)]
      exact ofReal_pow_cpow₂ (norm_pos_iff.2 (h.2 w)) 2 s
  have e3 : ω.χ ((adelicDet (((eI x 1).1, 1) : G K n)).1, 1) = ω.χ (adelicDet (eI x 1)) := congrArg _ (Prod.ext rfl (map_one _).symm)
  have r : ∀ w, (‖(of (x.1 w)).det‖ : ℂ) ^ s * (‖(of (x.1 w)).det‖ : ℂ) ^ (-(n : ℂ)) =
      E1.om ℝ (s - ((n : ℂ) - 1) / 2 - (n + 1) / 2) (of (x.1 w)).det := fun w => by
    rw [E1.om_apply₂, ← Complex.cpow_add _ _ (by simpa using h.1 w)]; congr 1; simp [LocalHarmonicAnalysis.Lr.dk]; ring
  have c : ∀ w, (‖(of (x.2 w)).det‖ : ℂ) ^ (2 * s) * (‖(of (x.2 w)).det‖ : ℂ) ^ (-(2 * n : ℂ)) =
      E1.om ℂ (s - ((n : ℂ) - 1) / 2 - (n + 1) / 2) (of (x.2 w)).det := fun w => by
    rw [E1.om_apply₂, ← Complex.cpow_add _ _ (by simpa using h.2 w)]; congr 1; simp [LocalHarmonicAnalysis.Lr.dk]; ring
  rw [aK, e1, e2, e3]
  simp only [ArchimedeanPrimalKernel, E1.zk, dX, ← r, ← c, Finset.prod_mul_distrib]; ring
theorem isCompact_setOf_inJ {S : Finset (Pl K)} {m : Pl K → ℕ} (hm : ∀ v ∈ S, 1 ≤ m v) : IsCompact {y : GF K n | inJ S m y} := by
  have c1 : Continuous fun y : GF K n => ((1, y) : G K n) := Continuous.prodMk_right 1
  refine Loc.Kf_compact.of_isClosed_subset (IsClosed.inter ?_ ?_) fun y hy => Loc.mem_Kf.2 fun v => ?_
  · change IsClosed {y | _}
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => (isClosed_setOf_isCongruentOneMatrix_cA v _).preimage c1
  · change IsClosed {y | _}
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => integralGLSubgroup_compact.isClosed.preimage (Loc.continuous_localComponent₂ v)
  · by_cases e : v ∈ S
    · exact principalCongruenceSubgroupGL_le₄ (m v) ((mem_principalCongruenceSubgroupGL_pos (hm v e)).2 fun a b => by simpa [Matrix.sub_apply] using hy.1 v e a b)
    · exact hy.2 v e
open scoped LocalHarmonicAnalysis.Lr in
theorem measurable_eI_left (y : GF K n) : Measurable fun x : ArchimedeanMatrixSpace K n => eI x y :=
  Measurable.comp (g := fun z : (AutomorphicRepresentationsGL.RP K → LocalHarmonicAnalysis.Lr.G ℝ n) × (CP K → LocalHarmonicAnalysis.Lr.G ℂ n) => ((z, y) : G K n))
    (@Continuous.measurable _ _ _ Prod.instMeasurableSpace _ _ _ _ _ (Continuous.prodMk_left y))
    ((CompatibilityTheory.measurable_pi_lambda _ fun i => measurable_un.comp (measurable_pi_apply i)).prodMap
      (CompatibilityTheory.measurable_pi_lambda _ fun i => measurable_un.comp (measurable_pi_apply i)))
set_option synthInstance.maxHeartbeats 80000 in
theorem primalBase : PrimalBase := by
  intro K _ _ n _ _ μ μf c hμ hμf c0 H ω S m P Q s φ C hω hm cφ hC hJ iZ
  have cJ := isCompact_setOf_inJ (n := n) hm
  have : SigmaCompactSpace (GF K n) := by
    first | exact sigmaCompactSpace_of_locallyCompact_secondCountable | infer_instance
  have : SigmaFinite μf := Measure.IsHaarMeasure.sigmaFinite μf
  have : SigmaFinite (E5.μI (K := K) (n := n)) := Measure.IsAddHaarMeasure.sigmaFinite _
  have ae : ∀ᵐ p ∂(E5.μI.prod μf), (∀ w, (of (p.1.1 w)).det ≠ 0) ∧ ∀ w, (of (p.1.2 w)).det ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_det (K := K) (n := n))
  have k : ∀ᵐ p ∂(E5.μI.prod μf), ker (aK ω P Q s) (FinitePrimalKernel ω S m s) S (eX p) * dX p =
      ArchimedeanPrimalKernel P Q (s - ((n : ℂ) - 1) / 2) p.1 * ω.χ (adelicDet (eI p.1 1)) * {y | inJ S m y}.indicator 1 p.2 := ae.mono fun p hp => by
    rw [ker_S, mul_right_comm, ← aK_mul_dX_eq ω P Q s p.2 hp]; rfl
  have me : Measurable fun x : ArchimedeanMatrixSpace K n => eI x (1 : GF K n) := measurable_eI_left 1
  refine ⟨(H _).1.2 (Integrable.congr ?_ (k.mono fun _ h => h.symm)), ?_⟩
  · exact (iZ.mul_bdd ((continuous_heckeCharacter_detA ω).measurable.comp me).aestronglyMeasurable (.of_forall fun x => (hω _).le)).mul_prod
      ((integrable_indicator_iff cJ.measurableSet).2 (integrableOn_const cJ.measure_lt_top.ne))
  rw [(H _).2, mul_assoc, integral_congr_ae (g := fun p => (ArchimedeanPrimalKernel P Q (s - ((n : ℂ) - 1) / 2) p.1 * (φ (eI p.1 1) *
    ω.χ (adelicDet (eI p.1 1)))) * {y | inJ S m y}.indicator 1 p.2) (k.mono fun p hp => ?_), integral_prod_mul
      (fun x => ArchimedeanPrimalKernel P Q (s - ((n : ℂ) - 1) / 2) x * (φ (eI x 1) * ω.χ (adelicDet (eI x 1)))), mul_comm (∫ _, _ ∂_),
    integral_indicator cJ.measurableSet]
  · simp [Measure.real]
  beta_reduce
  rw [mul_right_comm, hp]
  by_cases e : inJ S m p.2
  · rw [← hJ _ e (eI p.1 1), show eI p.1 1 * (1, p.2) = eX p by simp [eI, eX]]; ring
  · simp [indicator_of_notMem (show p.2 ∉ {y | inJ S m y} from e)]
end RankinSelbergTheory.GodementJacquetArchimedean
end
end
section
open NumberField Matrix MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetArchimedean
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.GodementJacquetGlobal RankinSelbergTheory.E5
open LocalHarmonicAnalysis.Lr.Z (Mt PP)
theorem hat_cont {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {n : ℕ} {τ : ι → 𝕜 →+* ℂ} {d a} (T : E1.Tau τ d a)
    (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] (P : PP ι n) : Continuous (E1.hat μ (E1.PolynomialGaussian τ P)) := by
  rw [funext fun y => show E1.hat μ (E1.PolynomialGaussian τ P) y = _ from E1.ft T μ P _]
  exact continuous_const.mul (((LocalHarmonicAnalysis.Lr.Z.continuous_ev_and_SG T.nm _).1.mul (LocalHarmonicAnalysis.Lr.Z.gs_cont _)).comp (continuous_const_smul _))
theorem measKd : DualKernelMeasurable := by
  intro K _ _ n ω P Q c t F cF
  have c1 : Continuous fun g : ArchimedeanGL₃ K n => ((g, 1) : G K n) := Continuous.prodMk_left 1
  have oi : Continuous fun g : G K n => (((ω.χ (adelicDet g))⁻¹ : ℂˣ) : ℂ) :=
    Units.continuous_coe_inv.comp (ω.cont.comp AutomorphicRepresentationsGL.continuous_adelicDet)
  constructor
  · have e : ∀ g : ArchimedeanGL₃ K n, ((adelicDet ((g, 1) : G K n)).1, 1) = adelicDet ((g, 1) : G K n) := fun g => Prod.ext rfl (map_one _).symm
    unfold dualArchimedeanKernel archHat
    simp only [stability_adI_eq_adI, e]
    refine (continuous_const.mul ((((continuous_finsetProd _ fun w _ => (hat_cont E1.tauR _ _).comp ?_).mul
      (continuous_finsetProd _ fun w _ => (hat_cont E1.tauC _ _).comp ?_)).mul (oi.comp c1)).mul (LocalIntegrandEulerProduct.cpow_cont t))).measurable
    · exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) ℝ)).comp ((continuous_apply w).comp continuous_fst)
    · exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) ℂ)).comp ((continuous_apply w).comp continuous_snd)
  · exact ((cF.comp (continuous_pi fun p => (continuous_apply _).comp mat_cont)).mul oi).measurable.mul
      ((Complex.measurable_ofReal.comp ad_cont.measurable).pow_const t)
end RankinSelbergTheory.GodementJacquetArchimedean
end
end
