import Gln.Functoriality.Statements.RealGroups.InvariantForm.IntegrationByParts
import Gln.Functoriality.Statements.RealGroups.InvariantForm.SesquilinearAveraging
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.BlockTriangular
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.LieAction
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.ArchimedeanPlace
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.SchurTest
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Form
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr.C
open LocalHarmonicAnalysis.Lr (dk)
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
variable {K : Type} [Field K] [NumberField K]
structure Env {𝕜 : Type} [RCLike 𝕜] (J : ∀ n, GLn n 𝕜 →* GK K n) (R : ∀ n, GK K n →* GLn n 𝕜) : Prop where
  plc : PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n)
  sm : ∀ n (φ : Fa K n), Fin' φ → ∀ g, SmoothG fun x => φ (g * J n x)
  ab : ∀ n y, abI (adelicDet (J n y)) = nu y
theorem smooth_comp_mul_embedding {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (j : GLn n 𝕜 →* GK K n) (c0 : RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n) (L : (Fin n → Fin n → 𝕜) →L[ℝ] RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n)
    (e : ∀ x : GLn n 𝕜, c0 + L x.val = RankinSelbergTheory.rI (j x).1) (hj : ∀ x, (j x).2 = 1) {φ : Fa K n} (h : RankinSelbergTheory.Sm φ)
    (g : GK K n) : SmoothG (fun x : GLn n 𝕜 => φ (g * j x)) := by
  refine ⟨fun x => RankinSelbergTheory.lc φ g (c0 + L x), (h g).comp (contDiff_const.add L.contDiff).contDiffOn fun x hx => ?_, fun x => ?_⟩
  · exact ⟨_, (e (GeneralLinearGroup.mkOfDetNeZero (of x) hx)).symm⟩
  · have e1 : c0 + L (fun a b => x.val a b) = RankinSelbergTheory.rI (j x).1 := e x
    show _ = RankinSelbergTheory.lc φ g (c0 + L (fun a b => x.val a b))
    rw [e1, RankinSelbergTheory.A1.localChart_matrixRealisation]
    have e2 : j x = ((j x).1, 1) := Prod.ext rfl (hj x)
    exact congrArg (fun z => φ (g * z)) e2
theorem env (hP : PlaceStructureHolds) : AtInfinitePlacesWithProjection (K := K) fun 𝕜 _ J R => Env J R :=
  ⟨fun w => ⟨(hP K).1.1 w, fun n φ h => smooth_comp_mul_embedding _ _ (AutomorphicRepComparison.LocalComponent.lR w).toContinuousLinearMap (AutomorphicRepComparison.LocalComponent.eR w) (fun _ => rfl) h.sm,
      fun n y => (RankinSelbergTheory.H.R.ad_jR_eq_norm_det w y).trans (by simp [nu])⟩,
    fun w => ⟨(hP K).1.2 w, fun n φ h => smooth_comp_mul_embedding _ _ (AutomorphicRepComparison.LocalComponent.lC w).toContinuousLinearMap (AutomorphicRepComparison.LocalComponent.eC w) (fun _ => rfl) h.sm,
      fun n y => (RankinSelbergTheory.H.ad_jC_eq_norm_det_sq w y).trans (by simp [nu])⟩⟩
variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {m : Fin r → ℕ} {J : ∀ n, GLn n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLn n 𝕜}
  {π : ∀ i, Cusp K (Fin (m i))}
theorem lieDeriv_eq_local_lieDeriv_one {n : ℕ} (j : GLn n 𝕜 →* GK K n) (X) (f : Fa K n) (g) : lieDerivativeAlong j X f g = lD X (fun x => f (g * j x)) 1 := by
  simp [lieDerivativeAlong]
theorem slice_apply₃ (f : Fa K (∑ i, m i)) (y) : slc f y = (dlt y)⁻¹ * f (adelicBlockDiagonal₂ y) := rfl
theorem nu_N {n : ℕ} {a b : Fin n} (h : a < b) (z : 𝕜) (t : ℝ) : nu (matrixExpGL (single a b z) t) = Real.exp (t * 0) := by
  have z (c) (x : 𝕜) : single a b x c c = 0 := by rw [single_apply, if_neg (by omega)]
  rw [nu, exp_n h.ne, det_of_isUpperTriangular (blockTriangular_one.add (blockTriangular_single (b := id) h.le _))]
  simp [z]
theorem nu_H {n : ℕ} (a : Fin n) (t : ℝ) : nu (matrixExpGL (single a a (1 : 𝕜)) t) = Real.exp (t * dk 𝕜) := by
  rw [nu, show single a a (1 : 𝕜) = _ from HH_eq_hD_single a, expG_hD_val, hD, det_diagonal, Finset.prod_eq_single a (fun b _ x => by simp [x]) (by simp)]
  simp [← Real.exp_nat_mul, mul_comm]
variable (hE : Env J R)
include hE
theorem has_lie {n : ℕ} {f : Fa K n} (hf : Fin' f) (X) (g) :
    HasDerivAt (fun t => f (g * J n (matrixExpGL X t))) (lieDerivativeAlong (J n) X f g) 0 := by
  have := hasDerivAt_lD_of_smoothG (hE.sm n f hf g) X 1
  simp only [one_mul] at this
  rwa [lieDeriv_eq_local_lieDeriv_one]
def LieDerivativeLinearMap {n : ℕ} {f : Fa K n} (hf : Fin' f) : Mx 𝕜 n →ₗ[ℝ] Fa K n :=
  LinearMap.pi fun g => LinearMap.proj 1 ∘ₗ lX (hE.sm n f hf g)
theorem LD_eq_lieD {n : ℕ} {f : Fa K n} (hf : Fin' f) (X) : LieDerivativeLinearMap hE hf X = lieDerivativeAlong (J n) X f :=
  funext fun g => (lieDeriv_eq_local_lieDeriv_one _ X f g).symm
theorem translate_lieDeriv_eq_adjoint {n : ℕ} (k : GK K n) (X) (f : Fa K n) :
    rt k (lieDerivativeAlong (J n) X f) = lieDerivativeAlong (J n) (Ad (R n k) X) (rt k f) := funext fun g => by
  have e (a) : k * J n a = J n (R n k * a * (R n k)⁻¹) * k := by
    have c (a) := hE.plc.commuteOfEqOne₂ n a (k * (J n (R n k))⁻¹) (by simp [hE.plc.sec])
    have := c (R n k * a * (R n k)⁻¹)
    rw [← mul_assoc, mul_inv_eq_iff_eq_mul] at this
    rw [this]; simp [mul_assoc]
  simp only [rt, lieDerivativeAlong, Ad_ap, expG_conj, mul_assoc g, e]
theorem modulus_mulSingle (i) (y : GLn (m i) 𝕜) : dlt (Pi.mulSingle i (J _ y) : AdelicLevi K m) = (nu y ^ rho m i : ℝ) := by
  rw [dlt, Finset.prod_eq_single i (fun j _ x => by rw [Pi.mulSingle_eq_of_ne x, ← map_one (J _), hE.ab]; simp [nu]) (by simp),
    Pi.mulSingle_eq_same, hE.ab]
variable (hG : Grp) (hI : InducedModuleBasicProperties) (h : ∀ i, 0 < m i)
include hG hI h
theorem sl_ev {f} (hf : f ∈ globalInducedModule π) {p y} (q : HasAdelicLeviComponent p y) (l : AdelicLevi K m) :
    slc f (l * y) = (dlt y)⁻¹ * slc (rt p f) l := by
  have := (hI K r m h π).2.2.1 f hf _ _ ((hG K r m).2.2.2.2.2.2.1 _ _ _ _ ((hG K r m).2.1 l) q) 1
  rw [mul_one, mul_one] at this
  rw [slice_apply₃, slice_apply₃, ← this, ((hG K r m).2.2.1 _ _).2.1, mul_inv]
  simp only [rt]; ring
theorem slice_lieDeriv_nilradical_eq_zero₂ {f} (hf : f ∈ globalInducedModule π) {a b : Fin (∑ i, m i)} (e : (finSigmaFinEquiv.symm a).1 < (finSigmaFinEquiv.symm b).1)
    (z : 𝕜) : slc (lieDerivativeAlong (J _) (single a b z) f) = 0 := funext fun y => by
  have k (t) : f (adelicBlockDiagonal₂ y * J _ (matrixExpGL (single a b z) t)) = f (adelicBlockDiagonal₂ y) := by
    have := (hI K r m h π).2.2.1 f hf _ _ ((hG K r m).2.2.2.2.2.2.1 _ _ _ _ ((hG K r m).2.1 y)
      (hE.plc.levJ r m _ _ (Stab.lev_N e z t))) 1
    rw [mul_one, mul_one] at this
    rw [this]; congr 2; ext1 i; simp
  simp [slice_apply₃, lieDerivativeAlong, k]
theorem hasDerivAt_slice_levi {f} (hf : f ∈ globalInducedModule π) (i) (a b : Fin (m i)) (z : 𝕜) (κ : ℝ)
    (hκ : ∀ t, nu (matrixExpGL (single a b z) t) = Real.exp (t * κ)) (l : AdelicLevi K m) :
    HasDerivAt (fun t : ℝ => slc f (l * Pi.mulSingle i (J _ (matrixExpGL (single a b z) t))))
      ((slc (lieDerivativeAlong (J _) (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) f) -
        ((κ * rho m i : ℝ) : ℂ) • slc f) l) 0 := by
  have q (t) : HasAdelicLeviComponent (J _ (matrixExpGL (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) t))
      (Pi.mulSingle i (J _ (matrixExpGL (single a b z) t)) : AdelicLevi K m) := by
    convert hE.plc.levJ r m _ _ (Stab.lev_L i a b z t) using 1
    funext j
    by_cases e : j = i
    · subst e; simp
    · simp [Pi.mulSingle_eq_of_ne e]
  have e (t : ℝ) : ((Real.exp (t * κ) ^ rho m i : ℝ) : ℂ)⁻¹ = Complex.exp (t * -((κ * rho m i : ℝ) : ℂ)) := by
    rw [← Real.exp_mul, Complex.ofReal_exp, ← Complex.exp_neg]; push_cast; ring_nf
  simp only [fun t => sl_ev hE hG hI h hf (q t) l, modulus_mulSingle hE, hκ, e, slice_apply₃, rt]
  have d (μ : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (t * μ)) μ 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const μ).cexp
  refine ((d _).mul ((has_lie hE (((hI K r m h π).1 f).1 hf).1 _ (adelicBlockDiagonal₂ l)).const_mul (dlt l)⁻¹)).congr_deriv ?_
  simp [slice_apply₃, expG_zero]; ring
theorem exists_slc_rt_eq_rt_slc_of_blockTriangular {t} (ht : t ∈ UnitaryMaximalCompact 𝕜 (Fin (∑ i, m i)))
    (b : t.val.BlockTriangular fun a => (finSigmaFinEquiv.symm a).1) :
    ∃ y : AdelicLevi K m, (∀ i, y i ∈ StandardMaximalCompactAdelic K _) ∧ ∀ f ∈ globalInducedModule π, slc (rt (J _ t) f) = rt y (slc f) := by
  obtain ⟨y, hy⟩ := Grp.exists_levi b
  have q := hE.plc.levJ r m _ _ hy
  obtain ⟨a, c⟩ := ((hG K r m).2.2.2.2.2.2.2.1 _ _ q).2.2 (hE.plc.kJ _ _ ht)
  refine ⟨_, a, fun f hf => funext fun l => ?_⟩
  have := sl_ev hE hG hI h hf q l
  rw [c, inv_one, one_mul] at this
  exact this.symm
end InducedModule.Form
end
