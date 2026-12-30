import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RepresentativeIndependence.LogDeterminantNorm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.ParabolicSubgroups
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Twist
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.WedgeCentralDirection
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}

def logNormDerivative (i : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) : ℝ := 2 * (Sy.HermitianBasisMatrix₂ (ofLex i).2).trace.re

theorem tr_single {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} (p : I) (Y : Matrix (Fin m) (Fin m) ℂ) :
    2 * ∑ p', ((Pi.single p Y : I → Matrix (Fin m) (Fin m) ℂ) p').trace.re = 2 * Y.trace.re := by
  rw [Finset.sum_eq_single p (fun p' _ h => by rw [Pi.single_eq_of_ne h]; simp) (fun h => absurd (Finset.mem_univ _) h),
    Pi.single_eq_same]

theorem sum_single {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] {m : ℕ} (a : (Σₗ _ : I, κ) → ℝ)
    (F : κ → Matrix (Fin m) (Fin m) ℂ) (p : I) :
    (∑ i : (Σₗ _ : I, κ), a i • (Pi.single (ofLex i).1 (F (ofLex i).2) : I → Matrix (Fin m) (Fin m) ℂ)) p = ∑ q, a (toLex ⟨p, q⟩) • F q := by
  rw [Finset.sum_apply, ← (toLex : (Σ _ : I, κ) ≃ Σₗ _ : I, κ).sum_comp, Fintype.sum_sigma, Finset.sum_eq_single p]
  · simp
  · intro p' _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [Pi.single_eq_of_ne (Ne.symm hp)]
  · exact fun h => absurd (Finset.mem_univ _) h

def CentralElement₃ (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) : (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).g := ∑ i, logNormDerivative (M := M) i • (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i

theorem logIdeleNormDet_fst_mul (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) :
    logIdeleNormDet (x.1 * g, x.2) = logIdeleNormDet x + logIdeleNormDet (g, (1 : AutomorphicCohomology.GfN D.K M.n)) := by
  rw [← logIdeleNormDet_mul]
  exact congrArg logIdeleNormDet (Prod.ext rfl (mul_one x.2).symm)

theorem logIdeleNormDet_mul_exp_basisVector (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (i : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) (t : ℝ) :
    logIdeleNormDet (x.1 * (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t, x.2) = logIdeleNormDet x + t * logNormDerivative i := by
  rw [logIdeleNormDet_fst_mul]
  congr 1
  refine (congrArg (fun g => logIdeleNormDet (D := D) (g, (1 : AutomorphicCohomology.GfN D.K M.n))) (ArtinGaloisProofs.DeterminantTwistForms.exp_basisVector_eq_mulSingle_matrixExp (ofLex i).1 (ofLex i).2 t)).trans ?_
  refine (congrArg Real.log (ArtinGaloisProofs.DeterminantTwistForms.ideleNorm_det_mulSingle_matrixExp (ofLex i).1 (Sy.hermitian_conjTranspose_Yv (ofLex i).2) t)).trans ?_
  rw [Real.log_exp]
  show _ = t * (2 * (Sy.HermitianBasisMatrix₂ (ofLex i).2).trace.re)
  ring

theorem sum_tr (m : ℕ) : ∑ q : Sy.ιP m, (Sy.HermitianBasisMatrix₂ q).trace.re • Sy.HermitianBasisMatrix₂ q = (1 : Matrix (Fin m) (Fin m) ℂ) := by
  have h := Sy.sum_ip_smul_Yv_of_hermitian (n := m) (Z := 1) Matrix.conjTranspose_one
  simpa [Sy.ip, Sy.hermitian_conjTranspose_Yv] using h

theorem Zc_val_eq_two_smul_one (p : AutomorphicRepresentationsGL.CP D.K) : (CentralElement₃ M).1 p = (2 : ℝ) • (1 : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) := by
  refine (congrFun (AddSubmonoidClass.coe_finsetSum _ _) p).trans ?_
  refine (sum_single (fun i => logNormDerivative (M := M) i) Sy.HermitianBasisMatrix₂ p).trans ?_
  rw [← sum_tr (M.n + 1), Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_smul]
  rfl

theorem prod_fac {I : Type} [Fintype I] (f : I → ℝ) (g : I → ℂ) (h : ∏ i, f i = 1) :
    ∏ i, ((f i : ℂ) * g i) = ∏ i, g i := by
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, h, Complex.ofReal_one, one_mul]

def eT (t : ℝ) : ℂˣ := Units.mk0 ((Real.exp (2 * t) : ℝ) : ℂ) (by simp [Real.exp_ne_zero])

theorem exp_centralElement_eq_scalar (t : ℝ) (p : AutomorphicRepresentationsGL.CP D.K) :
    (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) t p = Matrix.GeneralLinearGroup.scalar (Fin (M.n + 1)) (eT t) := by
  refine Units.ext ?_
  show ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.r ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) t)) p = _
  rw [(ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.r_ex, Pi.exp_def]
  show NormedSpace.exp (t • ((CentralElement₃ M).1 p)) = _
  rw [Zc_val_eq_two_smul_one, smul_smul]
  have : (t * 2) • (1 : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) = Matrix.diagonal fun _ => ((2 * t : ℝ) : ℂ) := by
    ext a b
    by_cases h : a = b <;> simp [h, Matrix.one_apply, Complex.real_smul, mul_comm]
  rw [this, Matrix.exp_diagonal]
  ext a b
  by_cases h : a = b <;> simp [h, eT, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]

theorem exp_centralElement_comm (t : ℝ) (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) :
    (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) t * g = g * (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) t := by
  let z : AutomorphicRepresentationsGL.CP D.K → GL (Fin (M.n + 1)) ℂ := (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) t
  let gq : AutomorphicRepresentationsGL.CP D.K → GL (Fin (M.n + 1)) ℂ := g
  show z * gq = gq * z
  funext p
  show z p * gq p = gq p * z p
  rw [show z p = _ from exp_centralElement_eq_scalar t p]
  exact Units.ext (by simp [Matrix.diagonal_mul, Matrix.mul_diagonal, ← Matrix.ext_iff, mul_comm])

theorem c_eq : ((M.n + 1 : ℕ) : ℝ) * 4 * Fintype.card (AutomorphicRepresentationsGL.CP D.K) = ∑ i, logNormDerivative (M := M) i * logNormDerivative i := by
  rw [UnitaryBaseChange.sum_lex]
  have h : ∀ p : AutomorphicRepresentationsGL.CP D.K, ∑ q : Sy.ιP (M.n + 1), logNormDerivative (M := M) (toLex ⟨p, q⟩) * logNormDerivative (M := M) (toLex ⟨p, q⟩) = ((M.n + 1 : ℕ) : ℝ) * 4 := by
    intro p
    have e := congrArg (fun X : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ => X.trace.re) (sum_tr (M.n + 1))
    simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one, Complex.re_sum, Complex.smul_re,
      Fintype.card_fin, Complex.natCast_re, smul_eq_mul] at e
    rw [← e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    show 2 * (Sy.HermitianBasisMatrix₂ q).trace.re * (2 * (Sy.HermitianBasisMatrix₂ q).trace.re) = _
    ring
  refine Eq.trans ?_ (Finset.sum_congr rfl fun p _ => (h p).symm)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_comm _ _

theorem c_ne : (∑ i, logNormDerivative (M := M) i * logNormDerivative i) ≠ 0 := by
  rw [← c_eq]
  have := ArtinGaloisProofs.cohn.nonempty_complexPlaces₄ (E := D.K)
  have : (Fintype.card (AutomorphicRepresentationsGL.CP D.K) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  positivity

theorem logIdeleNormDet_mul_exp_centralElement (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (t : ℝ) :
    logIdeleNormDet (x.1 * (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) t, x.2) = logIdeleNormDet x + t * ∑ i, logNormDerivative (M := M) i * logNormDerivative i := by
  rw [logIdeleNormDet_fst_mul, ← c_eq]
  congr 1
  let g : AutomorphicRepresentationsGL.CP D.K → GL (Fin (M.n + 1)) ℂ := (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) t
  refine (congrArg Real.log (ideleNorm_det_eq_prod_mul_finite g (1 : AutomorphicCohomology.GfN D.K M.n))).trans ?_
  rw [map_one, map_one, AutomorphicRepresentationsGL.finiteIdelicNorm_one, mul_one]
  have hg : ∀ p, ‖(g p).val.det‖ ^ 2 = Real.exp (4 * (M.n + 1 : ℕ) * t) := by
    intro p
    rw [show g p = _ from exp_centralElement_eq_scalar t p]
    rw [show (Matrix.GeneralLinearGroup.scalar (Fin (M.n + 1)) (eT t)).val = Matrix.diagonal (fun _ => ((eT t : ℂˣ) : ℂ)) from by simp]
    simp only [eT, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Units.val_mk0, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [Finset.prod_congr rfl fun p _ => hg p, Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, Real.log_exp]
  ring

theorem adp_mulVec_aV_of_mem_compact {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) :
    (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k *ᵥ (logNormDerivative (M := M)) = logNormDerivative := by
  set Sy0 := ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n
  let Tr : ((ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun X => 2 * ∑ p, (X p).trace.re
      map_add' := fun X Y => by simp [Matrix.trace_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r X => by simp [Matrix.trace_smul, ← Finset.mul_sum]; ring }
  have hY : ∀ i, Tr (Sy0.Y i).1 = logNormDerivative i := by
    intro i
    exact tr_single (ofLex i).1 (Sy.HermitianBasisMatrix₂ (ofLex i).2)
  have hr : Sy0.toLG.r k * Sy0.toLG.r k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hr' : Sy0.toLG.r k⁻¹ * Sy0.toLG.r k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h1 : (Sy0.adp k)ᵀ *ᵥ (logNormDerivative (M := M)) = logNormDerivative := by
    funext i
    have h := Sy0.adjointNoncompactEq k hk i
    have h2 := congrArg (fun X => Tr (X * Sy0.toLG.r k⁻¹)) h
    simp only [mul_assoc, hr, mul_one, map_sum, map_smul, hY, smul_eq_mul] at h2
    rw [← hY i]
    refine Eq.trans ?_ (Eq.trans h2.symm ?_)
    · simp [Matrix.mulVec, dotProduct, hY]
    · show 2 * ∑ p, ((Sy0.toLG.r k p * ((Sy0.Y i).1 p * Sy0.toLG.r k⁻¹ p))).trace.re = 2 * ∑ p, ((Sy0.Y i).1 p).trace.re
      refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
      rw [Matrix.trace_mul_comm, mul_assoc, show Sy0.toLG.r k⁻¹ p * Sy0.toLG.r k p = 1 from congrFun hr' p, mul_one]
  have ho : Sy0.adp k * (Sy0.adp k)ᵀ = 1 := mul_eq_one_comm.1 (Sy0.adjointP_orthogonal k hk)
  conv_lhs => rw [← h1, Matrix.mulVec_mulVec, ho, Matrix.one_mulVec]

theorem dW_Zc_eq_zero : M.u.w.dW (CentralElement₃ M) = 0 := by
  refine Matrix.ext fun a b => ?_
  have h1 := M.u.w.hasDerivAtCoefficient (CentralElement₃ M) a b
  have hc : ∀ t, M.u.w.W ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) t) a b = (1 : Matrix (ArtinGalois.ArchimedeanStandardDatum.δN M.l) (ArtinGalois.ArchimedeanStandardDatum.δN M.l) ℂ) a b := by
    intro t
    rw [UnitaryBaseChange.Sym.CoefficientSystem.pi_W, SP.piKronecker_apply₂]
    have hr : (0 : ℝ) < Real.exp (2 * t) := Real.exp_pos _
    have hf : ∀ i : AutomorphicRepresentationsGL.CP D.K, (M.u.c i).W ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) t i) (a i) (b i) = _ := fun i =>
      (congrArg (fun g => (M.u.c i).W g (a i) (b i)) ((exp_centralElement_eq_scalar t i).trans (one_mul _).symm)).trans
        (AutomorphicCohomology.ConjugateScalarFactor.fac (M.u.c i) M.l.ex (M.u.cW i) (M.l.hw i) (M.l.hw' i) 1 _ hr (eT t) rfl (a i) (b i))
    refine (Finset.prod_congr rfl fun i _ => hf i).trans ?_
    refine (prod_fac _ _ ?_).trans ?_
    · simp only [Units.val_one, Matrix.det_one, norm_one, Real.one_rpow, one_mul]
      exact ArtinGaloisProofs.cohn.S2 M.l _ hr
    have hx : ∀ i, M.l.ξ i 1 = 1 := fun i => (M.l.ξ i).map_one
    have hx' : ∀ i, M.l.ξ' i 1 = 1 := fun i => (M.l.ξ' i).map_one
    rw [Matrix.one_apply]
    split_ifs with h
    · subst h; exact Finset.prod_eq_one fun i _ => by rw [map_one (Matrix.GeneralLinearGroup.map (starRingEnd ℂ))]; erw [hx i, hx' i]; exact (congrArg₂ (· * ·) (Matrix.one_apply_eq _) (Matrix.one_apply_eq _)).trans (mul_one 1)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rcases not_and_or.1 (fun e : (a i).1 = (b i).1 ∧ (a i).2 = (b i).2 => hi (Prod.ext e.1 e.2)) with e | e 
      · rw [map_one (Matrix.GeneralLinearGroup.map (starRingEnd ℂ))]; erw [hx i, hx' i]
        exact (congrArg (· * _) (Matrix.one_apply_ne e)).trans (zero_mul _)
      · rw [map_one (Matrix.GeneralLinearGroup.map (starRingEnd ℂ))]; erw [hx i, hx' i]
        exact (congrArg (_ * ·) (Matrix.one_apply_ne e)).trans (mul_zero _)
  exact h1.unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq (Filter.Eventually.of_forall hc))

end ArtinGaloisProofs.WedgeCentralDirection
