import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Kernels.SumOfSquares
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Kernels.ArchimedeanKernel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionKernelExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def fp (y : G k m) : G k m := (jE (glInfiniteComponent y))⁻¹ * y

theorem ginf_fp_eq_one (Cm : AdelicGLComponentProperties k m) (y : G k m) : glInfiniteComponent (fp y) = 1 := by
  simp [fp, map_mul, map_inv, (Cm.jE _).1]
theorem localComponent_finitePart (Cm : AdelicGLComponentProperties k m) (y : G k m) (v) : gv v (fp y) = gv v y := by
  simp [fp, map_mul, map_inv, (Cm.jE _).2 v]
theorem fp_mul (Cm : AdelicGLComponentProperties k m) (x y : G k m) : fp (x * y) = fp x * fp y :=
  Cm.ext _ _ (by simp [map_mul, ginf_fp_eq_one Cm]) fun v => by simp [map_mul, localComponent_finitePart Cm]
theorem fp_inv (Cm : AdelicGLComponentProperties k m) (x : G k m) : fp x⁻¹ = (fp x)⁻¹ :=
  Cm.ext _ _ (by simp [map_inv, ginf_fp_eq_one Cm]) fun v => by simp [map_inv, localComponent_finitePart Cm]
theorem finitePart_archEmbed (Cm : AdelicGLComponentProperties k m) (o : GL (Fin m) (EE k)) : fp (jE o : G k m) = 1 := by
  simp [fp, (Cm.jE _).1]
theorem fp_near {M : (Ad k)ˣ} {z : G k m} (h : Near Set.univ 0 M z) : fp z = z := by
  simp [fp, infinite_component_eq_one_of_near_zero h]

def FiniteLevelSubgroup (Cm : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) : Subgroup (G k m) where
  carrier := {y | Near Set.univ 0 M (fp y)}
  mul_mem' {x y} hx hy := by
    show Near _ _ _ _
    rw [fp_mul Cm]; exact near_mul Cm hx hy
  one_mem' := by
    show Near _ _ _ _
    have : fp (1 : G k m) = 1 := by simp [fp]
    rw [this]; exact near_one _ _
  inv_mem' {x} hx := by
    show Near _ _ _ _
    rw [fp_inv Cm]; exact near_inv Cm hx

theorem mem_HM_iff (Cm : AdelicGLComponentProperties k m) {M : (Ad k)ˣ} {y : G k m} : y ∈ FiniteLevelSubgroup Cm M ↔
    ∀ v, gv v y ∈ KO v m ∧ ∀ a b, ‖((gv v y).val - 1) a b‖ ≤ ‖pv v M.val‖ := by
  show Near Set.univ 0 M (fp y) ↔ _
  unfold Near
  rw [ginf_fp_eq_one Cm]
  simp only [localComponent_finitePart Cm]
  exact ⟨fun h => h.2.2, fun h => ⟨by simp, fun v hv => absurd (mem_univ v) hv, h⟩⟩

theorem isClopen_HM (Cm : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) : IsClopen (FiniteLevelSubgroup Cm M : Set (G k m)) := by
  have o : IsOpen (FiniteLevelSubgroup Cm M : Set (G k m)) := Subgroup.isOpen_of_mem_nhds _
    (mem_of_superset (Cm.opn 1 M one_pos) fun y hy => (mem_HM_iff Cm).2 hy.2.2)
  exact ⟨Subgroup.isClosed_of_isOpen _ o, o⟩

theorem jE_mem_HM (Cm : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) (o : GL (Fin m) (EE k)) : (jE o : G k m) ∈ FiniteLevelSubgroup Cm M := by
  show Near _ _ _ _
  rw [finitePart_archEmbed Cm]; exact near_one _ _

theorem near_mem (Cm : AdelicGLComponentProperties k m) {M : (Ad k)ˣ} {z : G k m} (h : Near Set.univ 0 M z) : z ∈ FiniteLevelSubgroup Cm M := by
  show Near _ _ _ _
  rwa [fp_near h]

def ph (r : ℝ) (Z : GL (Fin m) (EE k)) : ℝ := ArchimedeanBumpKernel S r Z.val

theorem archBump_eq_smoothTransition_mul (r : ℝ) (Z : GL (Fin m) (EE k)) : ph r Z =
    Real.smoothTransition (r - S (Z.val - 1)) * Real.smoothTransition (r - S ((Z⁻¹ : GL (Fin m) (EE k)).val - 1)) := by
  unfold ph ArchimedeanBumpKernel
  rw [Ring.inverse_unit]

theorem continuous_archBump (r : ℝ) : Continuous (ph (k := k) (m := m) r) := by
  rw [show ph (k := k) (m := m) r = _ from funext (archBump_eq_smoothTransition_mul r)]
  exact (Real.smoothTransition.continuous.comp (continuous_const.sub (S_cont.comp (Units.continuous_val.sub continuous_const)))).mul
    (Real.smoothTransition.continuous.comp (continuous_const.sub (S_cont.comp (Units.continuous_coe_inv.sub continuous_const))))

theorem zero_le_ph (r : ℝ) (Z : GL (Fin m) (EE k)) : 0 ≤ ph r Z :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem archBump_inv (r : ℝ) (Z : GL (Fin m) (EE k)) : ph r Z⁻¹ = ph r Z := by
  rw [archBump_eq_smoothTransition_mul, archBump_eq_smoothTransition_mul, inv_inv, mul_comm]

theorem archBump_one_pos {r : ℝ} (r0 : 0 < r) : 0 < ph (k := k) (m := m) r 1 := by
  have : S (0 : Matrix (Fin m) (Fin m) (EE k)) = 0 := by simp [S]
  rw [archBump_eq_smoothTransition_mul, inv_one, Units.val_one, sub_self, this, sub_zero]
  exact mul_pos (Real.smoothTransition.pos_of_pos r0) (Real.smoothTransition.pos_of_pos r0)

theorem archBump_conj_orthogonal (r : ℝ) (o : GL (Fin m) (EE k)) (ho : transposeInverse₃ o = o) (Z : GL (Fin m) (EE k)) : ph r (o⁻¹ * Z * o) = ph r Z := by
  have h : ∀ Y : GL (Fin m) (EE k), (o⁻¹ * Y * o).val - 1 = (o⁻¹ : GL (Fin m) (EE k)).val * (Y.val - 1) * o.val := fun Y => by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.inv_mul]
  rw [archBump_eq_smoothTransition_mul, archBump_eq_smoothTransition_mul, h, show (o⁻¹ * Z * o)⁻¹ = o⁻¹ * Z⁻¹ * o by group, h, S_conj o ho, S_conj o ho]

theorem lt_of_archBump_ne_zero {r : ℝ} {Z : GL (Fin m) (EE k)} (h : ph r Z ≠ 0) : S (Z.val - 1) < r ∧ S ((Z⁻¹ : GL (Fin m) (EE k)).val - 1) < r := by
  have := lt_of_archimedeanBumpKernel_ne_zero h
  rwa [Ring.inverse_unit] at this

end GeneralLinearForms.Proofs₂.ConvolutionKernelExistence
