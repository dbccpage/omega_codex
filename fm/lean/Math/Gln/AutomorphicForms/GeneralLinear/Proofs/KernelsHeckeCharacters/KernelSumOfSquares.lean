import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Kernels.FinitePart
import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.SmoothingKernels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionKernelProperties
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.ConvolutionKernelExistence

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def ComplexPlacesSumSq (X : Matrix (Fin m) (Fin m) (EE k)) : ℝ :=
  ∑ a, ∑ b, ∑ w : {w : InfinitePlace k // w.IsComplex}, (((X a b).2 w).re ^ 2 + ((X a b).2 w).im ^ 2)
def T (X : Matrix (Fin m) (Fin m) (EE k)) : ℝ := S X + ComplexPlacesSumSq X

theorem Sc_nonneg (X : Matrix (Fin m) (Fin m) (EE k)) : 0 ≤ ComplexPlacesSumSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

def complexPlaceEntryRe (a b : Fin m) (w : {w : InfinitePlace k // w.IsComplex}) : Matrix (Fin m) (Fin m) (EE k) →ₗ[ℝ] ℝ where
  toFun X := ((X a b).2 w).re
  map_add' _ _ := rfl
  map_smul' c X := by
    show (c • (X a b).2 w).re = c • ((X a b).2 w).re
    simp
def cim (a b : Fin m) (w : {w : InfinitePlace k // w.IsComplex}) : Matrix (Fin m) (Fin m) (EE k) →ₗ[ℝ] ℝ where
  toFun X := ((X a b).2 w).im
  map_add' _ _ := rfl
  map_smul' c X := by
    show (c • (X a b).2 w).im = c • ((X a b).2 w).im
    simp

theorem T_smooth : ContDiff ℝ ∞ (T (k := k) (m := m)) := by
  refine S_smooth.add ?_
  unfold ComplexPlacesSumSq
  refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun w _ => (ContDiff.pow ?_ 2).add (ContDiff.pow ?_ 2)
  · exact (LinearMap.toContinuousLinearMap (complexPlaceEntryRe a b w)).contDiff
  · exact (LinearMap.toContinuousLinearMap (cim a b w)).contDiff

theorem T_cont : Continuous (T (k := k) (m := m)) :=
  S_cont.add (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun w _ =>
    have h : Continuous fun X : Matrix (Fin m) (Fin m) (EE k) => (X a b).2 w :=
      (continuous_apply w).comp (continuous_snd.comp ((continuous_apply b).comp (continuous_apply a)))
    ((Complex.continuous_re.comp h).pow 2).add ((Complex.continuous_im.comp h).pow 2))

theorem sq_le_Sc (X : Matrix (Fin m) (Fin m) (EE k)) (a b w) : ‖(X a b).2 w‖ ^ 2 ≤ ComplexPlacesSumSq X := by
  set f : Fin m → Fin m → {w : InfinitePlace k // w.IsComplex} → ℝ := fun a b w => ((X a b).2 w).re ^ 2 + ((X a b).2 w).im ^ 2
  have f0 : ∀ a b w, 0 ≤ f a b w := fun a b w => by positivity
  calc ‖(X a b).2 w‖ ^ 2 = f a b w := by rw [Complex.sq_norm, Complex.normSq_apply]; simp only [f]; ring
    _ ≤ ∑ w', f a b w' := Finset.single_le_sum (f := fun w' => f a b w') (fun _ _ => f0 _ _ _) (Finset.mem_univ w)
    _ ≤ ∑ b', ∑ w', f a b' w' := Finset.single_le_sum (f := fun b' => ∑ w', f a b' w')
        (fun _ _ => Finset.sum_nonneg fun _ _ => f0 _ _ _) (Finset.mem_univ b)
    _ ≤ ComplexPlacesSumSq X := Finset.single_le_sum (f := fun a' => ∑ b', ∑ w', f a' b' w')
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => f0 _ _ _) (Finset.mem_univ a)

theorem entry_le (X : Matrix (Fin m) (Fin m) (EE k)) (a b) : ‖X a b‖ ≤ √(T X) := by
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => ?_,
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => ?_⟩
  · rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt ((sq_le_S X a b w).trans (le_add_of_nonneg_right (Sc_nonneg X)))
  · exact Real.le_sqrt_of_sq_le ((sq_le_Sc X a b w).trans (le_add_of_nonneg_left (S_nonneg X)))

theorem opNorm_le_mul_sqrt_sumSq (X : Matrix (Fin m) (Fin m) (EE k)) : ‖X‖ ≤ m * √(T X) := by
  rw [Matrix.linfty_opNorm_def]
  have : ∀ i ∈ (Finset.univ : Finset (Fin m)), (∑ j, ‖X i j‖₊) ≤ (⟨m * √(T X), by positivity⟩ : NNReal) := fun i _ => by
    refine NNReal.coe_le_coe.1 ?_
    rw [NNReal.coe_sum]
    show _ ≤ (m : ℝ) * √(T X)
    calc ∑ j, (‖X i j‖₊ : ℝ) ≤ ∑ _j : Fin m, √(T X) := Finset.sum_le_sum fun j _ => by rw [coe_nnnorm]; exact entry_le X i j
      _ = m * √(T X) := by simp
  exact (NNReal.coe_le_coe.2 (Finset.sup_le this)).trans_eq rfl

def pt (r : ℝ) (Z : GL (Fin m) (EE k)) : ℝ := ArchimedeanBumpKernel T r Z.val

theorem pt_eq (r : ℝ) (Z : GL (Fin m) (EE k)) : pt r Z =
    Real.smoothTransition (r - T (Z.val - 1)) * Real.smoothTransition (r - T ((Z⁻¹ : GL (Fin m) (EE k)).val - 1)) := by
  unfold pt ArchimedeanBumpKernel
  rw [Ring.inverse_unit]

theorem pt_cont (r : ℝ) : Continuous (pt (k := k) (m := m) r) := by
  rw [show pt (k := k) (m := m) r = _ from funext (pt_eq r)]
  exact (Real.smoothTransition.continuous.comp (continuous_const.sub (T_cont.comp (Units.continuous_val.sub continuous_const)))).mul
    (Real.smoothTransition.continuous.comp (continuous_const.sub (T_cont.comp (Units.continuous_coe_inv.sub continuous_const))))

theorem pt_nonneg (r : ℝ) (Z : GL (Fin m) (EE k)) : 0 ≤ pt r Z :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem pt_inv (r : ℝ) (Z : GL (Fin m) (EE k)) : pt r Z⁻¹ = pt r Z := by
  rw [pt_eq, pt_eq, inv_inv, mul_comm]

theorem pt_one {r : ℝ} (r0 : 0 < r) : 0 < pt (k := k) (m := m) r 1 := by
  have : T (0 : Matrix (Fin m) (Fin m) (EE k)) = 0 := by simp [T, S, ComplexPlacesSumSq]
  rw [pt_eq, inv_one, Units.val_one, sub_self, this, sub_zero]
  exact mul_pos (Real.smoothTransition.pos_of_pos r0) (Real.smoothTransition.pos_of_pos r0)

theorem pt_ne {r : ℝ} {Z : GL (Fin m) (EE k)} (h : pt r Z ≠ 0) : T (Z.val - 1) < r ∧ T ((Z⁻¹ : GL (Fin m) (EE k)).val - 1) < r := by
  have := lt_of_archimedeanBumpKernel_ne_zero h
  rwa [Ring.inverse_unit] at this

end GeneralLinearForms.Proofs₂.ConvolutionKernelProperties
