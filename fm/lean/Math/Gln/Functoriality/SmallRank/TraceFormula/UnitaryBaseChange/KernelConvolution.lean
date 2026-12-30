import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModules
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.ProductTestFunctions
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.SmoothFunctions
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModuleAction
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction.E
open SimpleTraceFormula
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G] {μ : Measure G} [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
  {N : Type} [Fintype N] [DecidableEq N]
def cvC (μ : Measure G) (A B : G → Matrix N N ℂ) (x : G) : Matrix N N ℂ :=
  of fun P Q => ∫ y, (A (x * y) * B y⁻¹) P Q ∂μ
def HasContinuousCompactSupportEntries (A : G → Matrix N N ℂ) : Prop := ∀ P Q, Continuous (fun x => A x P Q) ∧ HasCompactSupport (fun x => A x P Q)
theorem matrixConvolution_apply_entry {A B : G → Matrix N N ℂ} (hA : HasContinuousCompactSupportEntries A) (hB : HasContinuousCompactSupportEntries B) (x : G) (P Q : N) :
    cvC μ A B x P Q = ∑ R, SimpleTraceFormula.cv μ (fun y => A y P R) (fun y => B y R Q) x := by
  simp only [cvC, of_apply, mul_apply]
  rw [integral_finset_sum _ fun R _ => ?_]
  · refine Finset.sum_congr rfl fun R _ => ?_
    rw [SimpleTraceFormula.cv]
    conv_rhs => rw [← integral_mul_left_eq_self _ x]
    simp [mul_assoc]
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hA P R).1.comp (continuous_const.mul continuous_id)).mul ((hB R Q).1.comp continuous_inv)
    · exact ((hA P R).2.comp_homeomorph (Homeomorph.mulLeft x)).mul_right
theorem hasCompactSupport_finset_sum {κ : Type} (s : Finset κ) (f : κ → G → ℂ) (h : ∀ k, HasCompactSupport (f k)) :
    HasCompactSupport (fun x => ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k).add ih
theorem CC_matrixConvolution {A B : G → Matrix N N ℂ} (hA : HasContinuousCompactSupportEntries A) (hB : HasContinuousCompactSupportEntries B) : HasContinuousCompactSupportEntries (cvC μ A B) := by
  intro P Q
  have : (fun x => cvC μ A B x P Q) = fun x => ∑ R, SimpleTraceFormula.cv μ (fun y => A y P R) (fun y => B y R Q) x :=
    funext fun x => matrixConvolution_apply_entry hA hB x P Q
  rw [this]
  have h := fun R => SimpleTraceFormula.TensorTestFunction.continuous_hasCompactSupport_convolution μ (hA P R).1 (hA P R).2 (hB R Q).1 (hB R Q).2
  exact ⟨continuous_finset_sum _ fun R _ => (h R).1,
    hasCompactSupport_finset_sum _ _ fun R => (h R).2⟩
theorem matrixConvolution_kronecker {δ : Type} [Fintype δ] [DecidableEq δ] (W : G →* Matrix δ δ ℂ) (A B : G → Matrix N N ℂ) (x : G) :
    cvC μ A B x ⊗ₖ W x = cvC μ (fun y => A y ⊗ₖ W y) (fun y => B y ⊗ₖ W y) x := by
  ext ⟨P, i⟩ ⟨Q, j⟩
  simp only [cvC, of_apply, kroneckerMap_apply, ← mul_kronecker_mul, ← map_mul, mul_inv_cancel_right]
  rw [integral_mul_const]
theorem map_ofReal_cvK {ι : Type} [Fintype ι] [LinearOrder ι] (Φ Φ' : G → Matrix (Finset ι) (Finset ι) ℝ) (x : G) :
    (cvK μ Φ Φ' x).map Complex.ofReal = cvC μ (fun y => (Φ y).map Complex.ofReal) (fun y => (Φ' y).map Complex.ofReal) x := by
  ext P Q
  simp only [cvK, cvC, of_apply, map_apply]
  rw [← integral_complex_ofReal]
  congr 1; funext y
  simp [mul_apply]
end UnitaryBaseChange.HarmonicModuleAction.E
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction.E
open SimpleTraceFormula
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
abbrev NN (ι δ : Type) := Finset ι × δ
def tw (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (y : G) : Matrix (NN ι δ) (NN ι δ) ℂ := (Φ y).map Complex.ofReal ⊗ₖ w.W y
def SupertraceInvolutionMatrix : Matrix (NN ι δ) (NN ι δ) ℂ :=
  (exteriorParityMatrix ℝ * Lam (S.s • (1 : Matrix ι ι ℝ))).map Complex.ofReal ⊗ₖ w.I
variable {μ : Measure G} [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
theorem phi_eq (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (x : G) :
    w.φ Φ x = ∑ u, ∑ v, SupertraceInvolutionMatrix w u v * tw w Φ x v u := by
  have e1 : (S.sc Φ x : ℂ) = ((exteriorParityMatrix ℝ * Lam (S.s • (1 : Matrix ι ι ℝ))).map Complex.ofReal * (Φ x).map Complex.ofReal).trace := by
    simp only [Sym.sc, trace, diag, mul_apply, map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [Sym.CoefficientSystem.φ, e1, ← trace_kronecker, mul_kronecker_mul, trace]
  simp [mul_apply, tw, SupertraceInvolutionMatrix]
variable {w}
theorem smooth_entry_twist {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (h : EulerPoincareKernel S μ Φ) (v t : NN ι δ) :
    IsLocallySmoothRestriction S.toLG (fun y => tw w Φ y v t) := by
  have h1 : IsLocallySmoothRestriction S.toLG (fun y => ((Φ y v.1 t.1 : ℝ) : ℂ)) :=
    (show IsLocallySmoothRestriction S.toLG (fun y => Φ y v.1 t.1) from h.sm v.1 t.1).comp Complex.ofRealCLM.contDiff
  have h2 : IsLocallySmoothRestriction S.toLG (fun y => w.W y v.2 t.2) := w.sm v.2 t.2
  simpa [tw, kroneckerMap_apply] using h1.mul h2
theorem cc_ent {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (h : EulerPoincareKernel S μ Φ) : HasContinuousCompactSupportEntries (tw w Φ) := fun v t =>
  ⟨(smooth_entry_twist h v t).cont, by
    have : HasCompactSupport fun y => ((Φ y v.1 t.1 : ℝ) : ℂ) := (h.cs v.1 t.1).comp_left Complex.ofReal_zero
    have e : (fun y => tw w Φ y v t) = (fun y => ((Φ y v.1 t.1 : ℝ) : ℂ)) * fun y => w.W y v.2 t.2 := by
      funext y; simp [tw, kroneckerMap_apply]
    rw [e]; exact this.mul_right⟩
theorem smooth_adjoint {a : G → ℂ} (h : IsLocallySmoothRestriction S.toLG a) : IsLocallySmoothRestriction S.toLG (SimpleTraceFormula.adj a) := by
  have := h.inv.comp (Complex.conjCLE.restrictScalars ℝ).contDiff
  show IsLocallySmoothRestriction S.toLG fun x => (starRingEnd ℂ) (a x⁻¹)
  simpa using this
end UnitaryBaseChange.HarmonicModuleAction.E
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction.E
open SimpleTraceFormula SimpleTraceFormula.TensorTestFunction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) (S : Sym G A ι κ)
theorem smooth_zero_function₃ : IsSmoothingFunction g.𝒩 g.hD (fun _ => (0 : ℂ)) := by
  have := (SimpleTraceFormula.adm g.H g.Γ g.μ g.D g.𝒩 g.hD g.vol g.disc).2.2.2.2.1 (fun _ => 0) (fun _ => 0) continuous_const
    HasCompactSupport.zero continuous_const HasCompactSupport.zero fun f _ => ⟨0, fun y => by simp⟩
  have e : SimpleTraceFormula.cv g.μ (fun _ : g.H => (0 : ℂ)) (fun _ => 0) = fun _ => 0 := by funext x; simp [SimpleTraceFormula.cv]
  rwa [e] at this
theorem smo_const_smul {F : g.H → ℂ} (h : IsSmoothingFunction g.𝒩 g.hD F) (c : ℂ) : IsSmoothingFunction g.𝒩 g.hD (c • F) := by
  have := (SimpleTraceFormula.adm g.H g.Γ g.μ g.D g.𝒩 g.hD g.vol g.disc).2.2.2.1 F _ c h (smooth_zero_function₃ g)
  have e : c • F + (fun _ => (0 : ℂ)) = c • F := by funext x; simp
  rwa [e] at this
theorem smo_finset_sum {T : Type} (s : Finset T) (F : T → g.H → ℂ) (h : ∀ t, IsSmoothingFunction g.𝒩 g.hD (F t)) :
    IsSmoothingFunction g.𝒩 g.hD (fun x => ∑ t ∈ s, F t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smooth_zero_function₃ g
  | insert t s ht ih =>
    have := (SimpleTraceFormula.adm g.H g.Γ g.μ g.D g.𝒩 g.hD g.vol g.disc).2.2.2.1 (F t) _ 1 (h t) ih
    have e : (1 : ℂ) • F t + (fun x => ∑ t ∈ s, F t x) = fun x => ∑ t ∈ insert t s, F t x := by
      funext x; simp [Finset.sum_insert ht]
    rwa [e] at this
theorem smo_left_translate₂ {F : g.H → ℂ} (h : IsSmoothingFunction g.𝒩 g.hD F) (x : g.H) : IsSmoothingFunction g.𝒩 g.hD fun y => F (x⁻¹ * y) :=
  ((SimpleTraceFormula.adm g.H g.Γ g.μ g.D g.𝒩 g.hD g.vol g.disc).2.2.1 F (fun _ => 0) h (integrable_zero _ _ _)).2 x
variable {S}
theorem smo_conv_tp (hSmt : g.SmoothedCuspFormsBounded₃ S) {a b : G → ℂ} (ha : Continuous a ∧ HasCompactSupport a) (hs : IsLocallySmoothRestriction S.toLG a)
    (hb : Continuous b ∧ HasCompactSupport b) {F F' : Gf → ℂ} (hF : IsLocallyConstantCompactSupport₂ F) (hF' : IsLocallyConstantCompactSupport₂ F') :
    IsSmoothingFunction g.𝒩 g.hD (SimpleTraceFormula.cv g.μ (tp g.e a F) (tp g.e b F')) :=
  (SimpleTraceFormula.adm g.H g.Γ g.μ g.D g.𝒩 g.hD g.vol g.disc).2.2.2.2.1 _ _ (continuous_tensorTestFunction g.e ha.1 hF.1.continuous) (hasCompactSupport_tensorTestFunction g.e ha.2 hF.2)
    (continuous_tensorTestFunction g.e hb.1 hF'.1.continuous) (hasCompactSupport_tensorTestFunction g.e hb.2 hF'.2) fun φ hφ => hSmt a F ha.2 hs hF φ hφ
end UnitaryBaseChange.HarmonicModuleAction.E
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction.E
open SimpleTraceFormula SimpleTraceFormula.TensorTestFunction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ) {μ : Measure G} [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
theorem twist_cvK_eq_matrixConvolution (Φ Φ' : G → Matrix (Finset ι) (Finset ι) ℝ) (x : G) :
    tw w (cvK μ Φ Φ') x = cvC μ (tw w Φ) (tw w Φ') x := by
  rw [tw, map_ofReal_cvK, matrixConvolution_kronecker]; rfl
theorem testFunction_convolution_expansion {Φ₁ Φ₂ Φ₃ Φ₄ : G → Matrix (Finset ι) (Finset ι) ℝ} (h1 : EulerPoincareKernel S μ Φ₁) (h2 : EulerPoincareKernel S μ Φ₂) (h3 : EulerPoincareKernel S μ Φ₃)
    (h4 : EulerPoincareKernel S μ Φ₄) (x : G) : w.φ (cvK μ (cvK μ Φ₁ Φ₂) (cvK μ Φ₃ Φ₄)) x = ∑ u, ∑ v, ∑ t, SupertraceInvolutionMatrix w u v *
      SimpleTraceFormula.cv μ (fun y => cvC μ (tw w Φ₁) (tw w Φ₂) y v t) (fun y => cvC μ (tw w Φ₃) (tw w Φ₄) y t u) x := by
  rw [phi_eq, twist_cvK_eq_matrixConvolution]
  have e : (fun y => tw w (cvK μ Φ₁ Φ₂) y) = cvC μ (tw w Φ₁) (tw w Φ₂) := funext fun y => twist_cvK_eq_matrixConvolution w _ _ y
  have e' : (fun y => tw w (cvK μ Φ₃ Φ₄) y) = cvC μ (tw w Φ₃) (tw w Φ₄) := funext fun y => twist_cvK_eq_matrixConvolution w _ _ y
  simp only [show tw w (cvK μ Φ₁ Φ₂) = cvC μ (tw w Φ₁) (tw w Φ₂) from e,
    show tw w (cvK μ Φ₃ Φ₄) = cvC μ (tw w Φ₃) (tw w Φ₄) from e']
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [matrixConvolution_apply_entry (CC_matrixConvolution (cc_ent h1) (cc_ent h2)) (CC_matrixConvolution (cc_ent h3) (cc_ent h4)), Finset.mul_sum]
end UnitaryBaseChange.HarmonicModuleAction.E
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction.E
open SimpleTraceFormula SimpleTraceFormula.TensorTestFunction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem conv_const_mul_left (μ : Measure G) (c : ℂ) (a b : G → ℂ) (x : G) :
    SimpleTraceFormula.cv μ (fun y => c * a y) b x = c * SimpleTraceFormula.cv μ a b x := by
  simp only [SimpleTraceFormula.cv, mul_assoc]; exact integral_const_mul c _
theorem tp_mul_sum_conv_eq_sum {T : Type} (s : Finset T) (c : ℂ) (a b : T → G → ℂ) {F F' : Gf → ℂ}
    (hF : SimpleTraceFormula.cv g.μf F F' = F) :
    tp g.e (fun y => c * ∑ t ∈ s, SimpleTraceFormula.cv g.μG (a t) (b t) y) F =
      fun h => ∑ t ∈ s, SimpleTraceFormula.cv g.μ (tp g.e (fun y => c * a t y) F) (tp g.e (b t) F') h := by
  haveI := g.hG; haveI := g.hf
  funext h
  simp only [cv_tp_tp g.e g.prod, hF, tp, conv_const_mul_left, Finset.mul_sum, Finset.sum_mul]
theorem admAt : AdmAt g S w := by
  intro hSmt lg Φ₁ Φ₂ Φ₃ Φ₄ h1 h2 h3 h4 s₀ f hf hcusp
  haveI := g.hG; haveI := g.hf
  obtain ⟨J, o, k, bi⟩ := SimpleTraceFormula.SmoothConvolutionOperator.ex_bi lg hf
  have ef : SimpleTraceFormula.cv g.μf f (eJ g.μf J) = f := cv_eJ_eq_self_of_right_invariant o k fun k hk x => (bi k hk x).2
  have ee : SimpleTraceFormula.cv g.μf (eJ g.μf J) (eJ g.μf J) = eJ g.μf J := cv_eJ_eq_self_of_right_invariant o k fun k hk x => eJ_mul_right_of_mem k hk x
  have lJ : IsLocallyConstantCompactSupport₂ (eJ g.μf J) := lcc_eJ o k
  set A2 := cvC g.μG (tw w Φ₁) (tw w Φ₂) with hA2
  set B2 := cvC g.μG (tw w Φ₃) (tw w Φ₄) with hB2
  have cA := CC_matrixConvolution (μ := g.μG) (cc_ent (w := w) h1) (cc_ent (w := w) h2)
  have cB := CC_matrixConvolution (μ := g.μG) (cc_ent (w := w) h3) (cc_ent (w := w) h4)
  have ad := SimpleTraceFormula.adm g.H g.Γ g.μ g.D g.𝒩 g.hD g.vol g.disc
  set Ψ0 : G → ℂ := fun x => ∑ u, ∑ v, ∑ t, SupertraceInvolutionMatrix w u v * SimpleTraceFormula.cv g.μG (fun y => A2 y v t) (fun y => B2 y t u) x with hΨ0
  have eΨ : ∀ x, w.φ (cvK g.μG (cvK g.μG Φ₁ Φ₂) (cvK g.μG Φ₃ Φ₄)) x = Ψ0 x := testFunction_convolution_expansion w h1 h2 h3 h4
  have ccv : ∀ u v t, Continuous (SimpleTraceFormula.cv g.μG (fun y => A2 y v t) (fun y => B2 y t u)) ∧
      HasCompactSupport (SimpleTraceFormula.cv g.μG (fun y => A2 y v t) (fun y => B2 y t u)) := fun u v t =>
    SimpleTraceFormula.TensorTestFunction.continuous_hasCompactSupport_convolution g.μG (cA v t).1 (cA v t).2 (cB t u).1 (cB t u).2
  have c0 : Continuous Ψ0 := continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun v _ =>
    continuous_finset_sum _ fun t _ => continuous_const.mul (ccv u v t).1
  have s0 : HasCompactSupport Ψ0 := hasCompactSupport_finset_sum _ _ fun u => hasCompactSupport_finset_sum _ _ fun v => hasCompactSupport_finset_sum _ _ fun t =>
    (ccv u v t).2.mul_left
  set Ψ : G → ℂ := fun x => w.φ (cvK g.μG (cvK g.μG Φ₁ Φ₂) (cvK g.μG Φ₃ Φ₄)) (s₀⁻¹ * x) with hΨ
  have eΨ' : Ψ = fun x => Ψ0 (s₀⁻¹ * x) := funext fun x => eΨ _
  have cΨ : Continuous Ψ := by rw [eΨ']; exact c0.comp (continuous_const.mul continuous_id)
  have sΨ : HasCompactSupport Ψ := by rw [eΨ']; exact s0.comp_homeomorph (Homeomorph.mulLeft s₀⁻¹)
  have c1 : Continuous (g.tensorTestFunction₂ Ψ f) := continuous_tensorTestFunction g.e cΨ hf.1.continuous
  have c2 : HasCompactSupport (g.tensorTestFunction₂ Ψ f) := hasCompactSupport_tensorTestFunction g.e sΨ hf.2
  let a : (NN ι δ × NN ι δ × NN ι δ) → g.H → ℂ := fun p => tp g.e (fun y => SupertraceInvolutionMatrix w p.1 p.2.1 * A2 (s₀⁻¹ * y) p.2.1 p.2.2) f
  let kk : (NN ι δ × NN ι δ × NN ι δ) → g.H → ℂ := fun p => tp g.e (fun y => B2 y p.2.2 p.1) (eJ g.μf J)
  have hp : ∀ (p : (NN ι δ × NN ι δ × NN ι δ)) h, SimpleTraceFormula.cv g.μ (a p) (kk p) h = SupertraceInvolutionMatrix w p.1 p.2.1 *
      SimpleTraceFormula.cv g.μG (fun y => A2 y p.2.1 p.2.2) (fun y => B2 y p.2.2 p.1) (s₀⁻¹ * (g.e h).1) * f (g.e h).2 := by
    intro p h
    simp only [a, kk]
    rw [cv_tp_tp g.e g.prod, ef]
    simp only [tp]
    rw [conv_const_mul_left, ← congrFun (convolution_translate_left (fun y => A2 y p.2.1 p.2.2) (fun y => B2 y p.2.2 p.1) s₀)]
  have hsum : ∀ h, g.tensorTestFunction₂ Ψ f h = ∑ p : (NN ι δ × NN ι δ × NN ι δ), SimpleTraceFormula.cv g.μ (a p) (kk p) h := by
    intro h
    simp only [hp, Fintype.sum_prod_type]
    show Ψ (g.e h).1 * f (g.e h).2 = _
    rw [eΨ', hΨ0]
    simp only [Finset.sum_mul, Fintype.sum_prod_type]
  have smA : ∀ p : (NN ι δ × NN ι δ × NN ι δ), IsSmoothingFunction g.𝒩 g.hD (a p) := by
    rintro ⟨u, v, t⟩
    have e1 : a (u, v, t) = fun x => tp g.e (fun y => SupertraceInvolutionMatrix w u v * A2 y v t) f ((j1 g.e s₀)⁻¹ * x) := by
      rw [tp_left_translate]
    rw [e1]; refine smo_left_translate₂ g ?_ _
    have e2 : (fun y => SupertraceInvolutionMatrix w u v * A2 y v t) =
        fun y => SupertraceInvolutionMatrix w u v * ∑ s, SimpleTraceFormula.cv g.μG (fun z => tw w Φ₁ z v s) (fun z => tw w Φ₂ z s t) y :=
      funext fun y => by rw [hA2, matrixConvolution_apply_entry (cc_ent (w := w) h1) (cc_ent (w := w) h2)]
    rw [e2, tp_mul_sum_conv_eq_sum g _ _ _ _ ef]
    exact smo_finset_sum g _ _ fun s => smo_conv_tp g hSmt
      ⟨continuous_const.mul (cc_ent (w := w) h1 v s).1, (cc_ent (w := w) h1 v s).2.mul_left⟩
      ((smooth_const_lieGroup _).mul (smooth_entry_twist (w := w) h1 v s)) (cc_ent (w := w) h2 s t) hf lJ
  have smK : ∀ p : (NN ι δ × NN ι δ × NN ι δ), IsSmoothingFunction g.𝒩 g.hD (adj (kk p)) := by
    rintro ⟨u, v, t⟩
    simp only [kk]
    rw [adj_tp, adjoint_subgroupIdempotent]
    have e2 : adj (fun y => B2 y t u) = fun y => 1 * ∑ s, SimpleTraceFormula.cv g.μG (adj fun z => tw w Φ₄ z s u)
        (adj fun z => tw w Φ₃ z t s) y := by
      funext y
      rw [one_mul]
      have : (fun y => B2 y t u) = fun y => ∑ s, SimpleTraceFormula.cv g.μG (fun z => tw w Φ₃ z t s) (fun z => tw w Φ₄ z s u) y :=
        funext fun y => by rw [hB2, matrixConvolution_apply_entry (cc_ent (w := w) h3) (cc_ent (w := w) h4)]
      rw [this]
      simp only [SimpleTraceFormula.adj, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact congrFun (adjoint_convolution₂ (fun z => tw w Φ₃ z t s) (fun z => tw w Φ₄ z s u)) y
    rw [e2, tp_mul_sum_conv_eq_sum g _ _ _ _ ee]
    exact smo_finset_sum g _ _ fun s => smo_conv_tp g hSmt
      ⟨continuous_const.mul (adj_cont (cc_ent (w := w) h4 s u).1), (adj_cs (cc_ent (w := w) h4 s u).2).mul_left⟩
      ((smooth_const_lieGroup _).mul (smooth_adjoint (smooth_entry_twist (w := w) h4 s u)))
      ⟨adj_cont (cc_ent (w := w) h3 t s).1, adj_cs (cc_ent (w := w) h3 t s).2⟩ lJ lJ
  refine ⟨c1, (ad.1 _ c1 c2).1, ⟨Fintype.card (NN ι δ × NN ι δ × NN ι δ), fun j => a ((Fintype.equivFin (NN ι δ × NN ι δ × NN ι δ)).symm j),
    fun j => kk ((Fintype.equivFin (NN ι δ × NN ι δ × NN ι δ)).symm j), fun j => ⟨smA _, smK _⟩, .of_forall fun h => ?_⟩,
    (ad.1 _ c1 c2).2 g.closed hcusp⟩
  rw [hsum h]
  exact (Equiv.sum_comp (Fintype.equivFin (NN ι δ × NN ι δ × NN ι δ)).symm (fun p => SimpleTraceFormula.cv g.μ (a p) (kk p) h)).symm
end UnitaryBaseChange.HarmonicModuleAction.E
end
end
section
open MeasureTheory Filter Topology Matrix
open LocalHarmonicAnalysis SimpleTraceFormula
open scoped InnerProductSpace Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem sq_nhds {K : Subgroup G} (hK : IsCompact (K : Set G)) {W : Set G} (hW : IsOpen W) (hKW : (K : Set G) ⊆ W) :
    ∃ V, IsOpen V ∧ (K : Set G) ⊆ V ∧ V * V ⊆ W := by
  obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ := generalized_tube_lemma hK hK (hW.preimage continuous_mul)
    fun p hp => hKW (K.mul_mem hp.1 hp.2)
  refine ⟨u ∩ v, hu.inter hv, Set.subset_inter hKu hKv, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact huv (show (a, b) ∈ u ×ˢ v from ⟨ha.1, hb.2⟩)
theorem cvK_eq_zero_of_notMem_mul {μ : Measure G} {Φ Φ' : G → Matrix (Finset ι) (Finset ι) ℝ} {V V' : Set G}
    (h : ∀ x ∉ V, Φ x = 0) (h' : ∀ x ∉ V', Φ' x = 0) {x : G} (hx : x ∉ V * V') : cvK μ Φ Φ' x = 0 := by
  ext P Q
  simp only [cvK, Matrix.of_apply, Matrix.zero_apply]
  rw [← integral_zero G ℝ (μ := μ)]
  congr 1; ext y
  by_cases hy : x * y ∈ V
  · have : y⁻¹ ∉ V' := fun hy' => hx (Set.mem_mul.2 ⟨x * y, hy, y⁻¹, hy', mul_inv_cancel_right x y⟩)
    rw [h' _ this, Matrix.mul_zero]; rfl
  · rw [h _ hy, Matrix.zero_mul]; rfl
theorem phi_cc {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : EulerPoincareKernel S g.μG Φ) :
    Continuous (w.φ Φ) ∧ HasCompactSupport (w.φ Φ) := by
  have := g.hG
  have e : w.φ Φ = fun x => ∑ u, ∑ v, E.SupertraceInvolutionMatrix w u v * E.tw w Φ x v u := funext fun x => E.phi_eq w Φ x
  have cc := E.cc_ent (μ := g.μG) (w := w) hΦ
  rw [e]
  exact ⟨continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => continuous_const.mul (cc v u).1,
    E.hasCompactSupport_finset_sum _ _ fun u => E.hasCompactSupport_finset_sum _ _ fun v => (cc v u).2.mul_left⟩
theorem op_trans {φ : G → ℂ} (hφ : Integrable φ g.μG) (s : G) :
    SimpleTraceFormula.Op g.π1 g.μG (fun x => φ (s⁻¹ * x)) = g.π1.L s * SimpleTraceFormula.Op g.π1 g.μG φ := by
  have := g.hG
  have hφ' : Integrable (fun x => φ (s⁻¹ * x)) g.μG := hφ.comp_mul_left s⁻¹
  ext v
  rw [SimpleTraceFormula.Op, dif_pos hφ', SimpleTraceFormula.Op, dif_pos hφ]
  show ∫ x, φ (s⁻¹ * x) • g.π1.ρ x v ∂g.μG = g.π1.L s (∫ x, φ x • g.π1.ρ x v ∂g.μG)
  rw [← (g.π1.L s).integral_comp_comm (g.π1.op_int hφ v),
    ← integral_mul_left_eq_self (fun x => φ (s⁻¹ * x) • g.π1.ρ x v) s]
  congr 1; ext x
  rw [inv_mul_cancel_left, map_smul, UnitaryContinuousRep.L_apply, g.π1.mul]
theorem op_comm_Bf {φ : G → ℂ} (hφ : Integrable φ g.μG) {f : Gf → ℂ} (hf : Integrable f g.μf) (v : g.π.E) :
    g.π1.op g.μG hφ (SecondFactorIntegratedOperator g f v) = SecondFactorIntegratedOperator g f (g.π1.op g.μG hφ v) := by
  have := g.hG
  show ∫ x, φ x • g.π1.ρ x (SecondFactorIntegratedOperator g f v) ∂g.μG = SecondFactorIntegratedOperator g f (∫ x, φ x • g.π1.ρ x v ∂g.μG)
  rw [← (SecondFactorIntegratedOperator g f).integral_comp_comm (g.π1.op_int hφ v)]
  congr 1; ext x
  rw [map_smul]; congr 1; exact (Bf_rho_j1_comm hf x v).symm
section th
variable {g} {s₀ : G} {θf : Gf → Gf} (hT : g.Th S s₀ θf)
def θfH : Gf →* Gf where
  toFun := θf
  map_one' := θf_one hT
  map_mul' x y := by
    have h := congrArg (fun h => (g.e h).2) (map_mul g.θ (g.j2 x) (g.j2 y))
    simp only [← map_mul g.j2, θ_j2 hT, e_j2, map_mul g.e, Prod.snd_mul] at h
    simpa [e_j2] using h
include hT in
theorem exU (lg : HasCompactOpenSubgroupBasis Gf) {f : Gf → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : ∃ U : Subgroup Gf, IsOpen (U : Set Gf) ∧
    (∀ u ∈ U, θf u ∈ U) ∧ ∀ u ∈ U, ∀ y, f (u * y) = f y := by
  have := g.hf
  obtain ⟨K, hKo, -, hK⟩ := (SimpleTraceFormula.operatorDatum Gf g.μf lg).1 f hf
  refine ⟨K ⊓ K.comap (θfH hT), hKo.inter (hKo.preimage (θf_cont hT)), fun u hu => ⟨hu.2, ?_⟩,
    fun u hu y => (hK u hu.1 y).1⟩
  show θf (θf u) ∈ K
  rw [θf_inv hT]; exact hu.1
end th
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Filter Topology Matrix
open LocalHarmonicAnalysis SimpleTraceFormula
open scoped InnerProductSpace Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem autAt (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (hDec : EulerPoincareDecomposition) : AutAt g w := by
  intro lg hSmt hII s₀ θf hT
  have := g.hG; have := g.hf
  obtain ⟨I₀, hI, hstf⟩ := SimpleTraceFormula.twistedKernelTraceFormula_of_traceCalculus SimpleTraceFormula.traceCalculus_holds g.H g.Γ g.μ g.D g.𝒩 g.hD g.vol g.disc g.θ g.aut
  refine ⟨MM g w, (HarmonicCochains g w).subtype, HarmonicModuleOperator w hEx hSp hId hT hI lg,
    { inj := Subtype.val_injective
      range := fun c => by
        constructor
        · rintro ⟨y, rfl⟩; exact y.2
        · intro h; exact ⟨⟨c, h⟩, rfl⟩
      eqv := fun x y p => rfl
      act := ⟨I₀, hI, fun y => rfl⟩
      hm := ⟨smooth g w, admis g w hEx hSp hId lg, unitz g w⟩
      span := iSup_irreducible_harmonicCochains_eq_top g w hEx hSp hId lg
      closed := fun Z hZ hy => closedH g w hEx hSp hId lg hZ hy },
    IM_sq w hT hI hEx hSp hId lg hII, fun x => IM_tw w hT hI hEx hSp hId lg x, fun V hVo hKV => ?_⟩
  obtain ⟨Vsp, hVso, hKVs, hVsp⟩ := hSp hId G A ι κ S g.μG inferInstance inferInstance
  obtain ⟨V1, hV1o, hKV1, hV1⟩ := sq_nhds S.cpt (hVo.inter hVso) (Set.subset_inter hKV hKVs)
  obtain ⟨V2, hV2o, hKV2, hV2⟩ := sq_nhds S.cpt hV1o hKV1
  obtain ⟨Φ₀, hΦ₀, hsupp₀⟩ := (hEx G A ι κ S g.μG inferInstance inferInstance).1 V2 hV2o hKV2
  have hcl := (hEx G A ι κ S g.μG inferInstance inferInstance).2
  have hΦ₂ : EulerPoincareKernel S g.μG (cvK g.μG Φ₀ Φ₀) := hcl _ _ hΦ₀ hΦ₀
  have hΦ : EulerPoincareKernel S g.μG (cvK g.μG (cvK g.μG Φ₀ Φ₀) (cvK g.μG Φ₀ Φ₀)) := hcl _ _ hΦ₂ hΦ₂
  have s2 : ∀ x ∉ V1, cvK g.μG Φ₀ Φ₀ x = 0 := fun x hx => cvK_eq_zero_of_notMem_mul hsupp₀ hsupp₀ fun h => hx (hV2 h)
  have s4 : ∀ x ∉ V ∩ Vsp, cvK g.μG (cvK g.μG Φ₀ Φ₀) (cvK g.μG Φ₀ Φ₀) x = 0 :=
    fun x hx => cvK_eq_zero_of_notMem_mul s2 s2 fun h => hx (hV1 h)
  refine ⟨_, hΦ, fun x hx => s4 x fun h => hx h.1, fun f hf hcusp => ?_⟩
  set Φ := cvK g.μG (cvK g.μG Φ₀ Φ₀) (cvK g.μG Φ₀ Φ₀)
  obtain ⟨U, hUo, hθU, hL⟩ := exU hT lg hf
  have hφ := phi_cc g w hΦ
  have hφi : Integrable (w.φ Φ) g.μG := hφ.1.integrable_of_hasCompactSupport hφ.2
  have hai : Integrable (fun x => w.φ Φ (s₀⁻¹ * x)) g.μG := hφi.comp_mul_left s₀⁻¹
  have hfi := fint g hf
  have hadm := E.admAt g w hSmt lg Φ₀ Φ₀ Φ₀ Φ₀ hΦ₀ hΦ₀ hΦ₀ hΦ₀ s₀ f hf hcusp
  obtain ⟨-, -, htr⟩ := hstf _ hadm
  obtain ⟨-, hop⟩ := operator_tensor_factors g _ f hai hfi
  rw [hop, op_trans g hφi s₀] at htr
  have hT' : (I₀.toContinuousLinearEquiv : g.π.E →L[ℂ] g.π.E) *
      (g.π1.L s₀ * SimpleTraceFormula.Op g.π1 g.μG (w.φ Φ) * SimpleTraceFormula.Op (π2 g) g.μf f) =
      (M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) ∘L g.π1.op g.μG hφi := by
    ext v
    rw [show SimpleTraceFormula.Op g.π1 g.μG (w.φ Φ) = g.π1.op g.μG hφi by rw [SimpleTraceFormula.Op, dif_pos hφi]]
    show I₀ (g.π1.L s₀ (g.π1.op g.μG hφi (SecondFactorIntegratedOperator g f v))) = M0 s₀ I₀ (SecondFactorIntegratedOperator g f (g.π1.op g.μG hφi v))
    rw [op_comm_Bf g hφi hfi]; rfl
  rw [hT'] at htr
  have hr : ∀ v, ((M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) ∘L g.π1.op g.μG hφi) v ∈ LevelFixedVectors₄ g U := fun v => M0_Bf_mem_FU hT hI hf hθU hL _
  haveI : CompleteSpace (LevelFixedVectors₄ g U) := (isClosed_FU g U).completeSpace_coe
  have h2 := tr_up SimpleTraceFormula.traceCalculus_holds (tr_down SimpleTraceFormula.traceCalculus_holds htr hr)
  have e : (LevelFixedVectors₄ g U).subtypeL ∘L ((LevelFixedVectors₄ g U).orthogonalProjectionOnto ∘L ((M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) ∘L g.π1.op g.μG hφi) ∘L
      (LevelFixedVectors₄ g U).subtypeL) ∘L (LevelFixedVectors₄ g U).orthogonalProjectionOnto =
      (M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) ∘L g.π1.op g.μG hφi ∘L (LevelFixedVectors₄ g U).starProjection := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact (LevelFixedVectors₄ g U).starProjection_eq_self_iff.2 (M0_Bf_mem_FU hT hI hf hθU hL _)
  rw [e] at h2
  have hsp := hVsp Φ hΦ (fun x hx => s4 x fun h => hx h.2) δ w
  have c1 := trace_restrict_levelFixed g w SimpleTraceFormula.traceCalculus_holds hDec hUo hsp hφi (M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) (M0_comp_Bf_twisted_equivariant hT hI hf)
    (fun v hv => M0_comp_Bf_mem_Y w hT hI hf hv) (fun v hv => M0_Bf_mem_orthogonal w hT hI hf hv) (fun v _ => M0_Bf_mem_FU hT hI hf hθU hL v)
    hφ.1 hφ.2 h2
  rw [c1, tr_id w hEx hSp hId hUo hT hI lg hf hθU hL]
end UnitaryBaseChange.HarmonicModuleAction
namespace UnitaryBaseChange
theorem aut : HarmonicModuleStatement := by
  intro hEx hSp hId hDec G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g S w
  exact HarmonicModuleAction.autAt g w hEx hSp hId hDec
end UnitaryBaseChange
end
end
