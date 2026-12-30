import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ConeCombinatorics
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.Embeddings
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
open TensorTestFunction SimpleTraceFormulaKernel
section
variable {F L : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} (b : BaseChangeDecomposition σ m n T N)
theorem isEmpty_RP_baseField : IsEmpty (AutomorphicRepresentationsGL.RP F) :=
  ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩
include b in
theorem isEmpty_RP_extensionField : IsEmpty (AutomorphicRepresentationsGL.RP L) := ⟨fun w => isEmpty_RP_baseField.false ⟨w.1.comap (algebraMap F L), w.2.comap _⟩⟩
theorem κκ (p) (x : ℂ) : b.κ p (b.κ p x) = x := by rcases (b.κ_spec p).1 with h | h <;> simp [h]
theorem κκ' (p) (g : GL (Fin n) ℂ) : GeneralLinearGroup.map (b.κ p) (GeneralLinearGroup.map (b.κ p) g) = g :=
  Units.ext (Matrix.ext fun i j => κκ b p _)
theorem kappa_contDiff (p) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b.κ p) := by
  rcases (b.κ_spec p).1 with h | h <;> rw [h]
  exacts [contDiff_id, Complex.conjCLE.contDiff]
theorem κ_cont (p) : Continuous (GeneralLinearGroup.map (n := Fin n) (b.κ p)) :=
  Units.continuous_map (continuous_id.matrix_map (kappa_contDiff b p).continuous)
theorem inf_eq (x : GA L (Fin n)) (k) : ((b.eL x).1.1 k).1 =
    (1, fun p => GeneralLinearGroup.map (b.κ (p, k)) (x.1.2 (b.wI (p, k)))) :=
  have := isEmpty_RP_baseField (F := F)
  Prod.ext (Subsingleton.elim _ _) (funext fun p => by simp only [b.L_inf x (p, k), κκ'])
def eI : ArchimedeanGL₄ L n ≃ₜ* (Fin (m + 1) → ArchimedeanGL₄ F n) where
  toFun y k := (1, fun p => GeneralLinearGroup.map (b.κ (p, k)) (y.2 (b.wI (p, k))))
  invFun z := (1, fun x => GeneralLinearGroup.map (b.κ (b.wI.symm x)) ((z (b.wI.symm x).2).2 (b.wI.symm x).1))
  left_inv y := have := isEmpty_RP_extensionField b; Prod.ext (Subsingleton.elim _ _) (funext fun x => by simp [κκ'])
  right_inv z := have := isEmpty_RP_baseField (F := F); funext fun k => Prod.ext (Subsingleton.elim _ _) (funext fun x => by simp [κκ'])
  map_mul' x y := funext fun k => Prod.ext (by simp) (funext fun p => by simp)
  continuous_toFun := continuous_pi fun k => continuous_const.prodMk (continuous_pi fun p =>
    (κ_cont b _).comp ((continuous_apply _).comp continuous_snd))
  continuous_invFun := continuous_const.prodMk (continuous_pi fun x =>
    (κ_cont b _).comp ((continuous_apply _).comp (continuous_snd.comp (continuous_apply _))))
def tn (a : ArchimedeanGL₄ F n → ℂ) (y : ArchimedeanGL₄ L n) : ℂ := piTensorFunction (fun _ => a) (eI b y)
theorem AL_eq_tn (h) : ArchimedeanTensorPower b h = tn b h := funext fun y => Finset.prod_congr rfl fun k _ => by rw [inf_eq]; rfl
theorem tensorPower_continuous_compactSupport {a} (h : IsContinuousCompactSupport₉ a) : IsContinuousCompactSupport₉ (tn b a) :=
  have := cc_ox_of_forall_cc (f := fun _ : Fin (m + 1) => a) fun _ => h
  ⟨this.1.comp (eI b).continuous, this.2.comp_homeomorph (eI b).toHomeomorph⟩
theorem smI_const_mul_tn {a} (h : SmI a) (c : ℂ) : SmI fun y => c * tn b a y := by
  refine ⟨(tensorPower_continuous_compactSupport b (cc_of_smI h)).2.mul_left, ?_⟩
  obtain ⟨-, Φ, cd, e⟩ := h
  refine ⟨fun X => c * ∏ k, Φ (fun _ i j => (1 : Matrix _ _ ℝ) i j, fun p i j => b.κ (p, k) (X.2 (b.wI (p, k)) i j)),
    contDiff_const.mul (contDiff_prod fun k _ => cd.comp (contDiff_const.prodMk (contDiff_pi.2 fun p => contDiff_pi.2 fun i =>
      contDiff_pi.2 fun j => (kappa_contDiff b _).comp (by fun_prop)))), fun g => ?_⟩
  simp only [tn, piTensorFunction, e]; rfl
theorem tensorPower_convolution : ∃ r : ℂ, r ≠ 0 ∧ ∀ x y, cv (mI L n) (tn b x) (tn b y) = fun g => r * tn b (cv (mI F n) x y) g := by
  have : ((mI L n).map (eI b)).IsHaarMeasure := (eI b).isHaarMeasure_map _
  let M : Measure (Fin (m + 1) → ArchimedeanGL₄ F n) := Measure.pi fun _ => mI F n
  refine ⟨(Measure.haarScalarFactor ((mI L n).map (eI b)) M : ℝ), by
    exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne', fun x y => funext fun g => ?_⟩
  have e := Measure.isMulLeftInvariant_eq_smul ((mI L n).map (eI b)) M
  have i := integral_map_equiv (μ := mI L n) (eI b).toHomeomorph.toMeasurableEquiv
    fun z => piTensorFunction (fun _ => x) z * piTensorFunction (fun _ => y) (z⁻¹ * eI b g)
  rw [tn, ← convolution_pi_tensor, SimpleTraceFormula.cv, SimpleTraceFormula.cv, ← Complex.real_smul, ← NNReal.smul_def, ← integral_smul_nnreal_measure, ← e]
  refine .trans ?_ i.symm
  simp only [tn, map_mul, map_inv]; rfl
theorem convolution_const_mul_left₂ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (m : Measure G) (c : ℂ) (x y : G → ℂ) :
    cv m (fun g => c * x g) y = fun g => c * cv m x y g := funext fun g => by
  simp only [SimpleTraceFormula.cv, mul_assoc, integral_const_mul]
theorem cv_const_mul_right {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (m : Measure G) (c : ℂ) (x y : G → ℂ) :
    cv m x (fun g => c * y g) = fun g => c * cv m x y g := funext fun g => by
  simp only [SimpleTraceFormula.cv, mul_left_comm _ c, integral_const_mul]
end
theorem arch : ArchimedeanTestFunctions₂ := fun F L _ _ _ _ _ _ _ σ m n _ _ _ _ h hh => ⟨archimedeanTest_iterConvolution hh m, fun T N b => by
  obtain ⟨a₁, b₁, b₂, a₂, h1, h2, c1, s1, c2, s2, rfl⟩ := hh
  obtain ⟨r, r0, hr⟩ := tensorPower_convolution b
  have x := tensorPower_continuous_compactSupport b ⟨c1, s1⟩
  have y := tensorPower_continuous_compactSupport b ⟨c2, s2⟩
  refine ⟨_, tn b b₁, tn b b₂, _, smI_const_mul_tn b h1 (r ^ 3)⁻¹, smI_const_mul_tn b h2 1, x.1, x.2, y.1, y.2, ?_⟩
  simp only [AL_eq_tn, convolution_const_mul_left₂, cv_const_mul_right, hr]
  ext g; field_simp⟩
end SimpleTraceFormula.SpectralComparison
