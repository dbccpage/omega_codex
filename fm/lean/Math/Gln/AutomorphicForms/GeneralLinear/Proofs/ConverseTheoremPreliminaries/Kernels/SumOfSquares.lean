import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.Smoothing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Iwasawa.CompactSets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionKernelExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section infinite
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def S (X : Matrix (Fin m) (Fin m) (EE k)) : ℝ := ∑ a, ∑ b, ∑ w : {w : InfinitePlace k // w.IsReal}, ((X a b).1 w) ^ 2

theorem S_nonneg (X : Matrix (Fin m) (Fin m) (EE k)) : 0 ≤ S X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem S_cont : Continuous (S (k := k) (m := m)) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun w _ =>
    ((continuous_apply w).comp (continuous_fst.comp ((continuous_apply b).comp (continuous_apply a)))).pow 2

def coord (a b : Fin m) (w : {w : InfinitePlace k // w.IsReal}) : Matrix (Fin m) (Fin m) (EE k) →ₗ[ℝ] ℝ where
  toFun X := (X a b).1 w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem S_smooth : ContDiff ℝ ∞ (S (k := k) (m := m)) := by
  unfold S
  refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun w _ => ContDiff.pow ?_ 2
  exact (LinearMap.toContinuousLinearMap (coord a b w)).contDiff

theorem sq_le_S (X : Matrix (Fin m) (Fin m) (EE k)) (a b w) : ((X a b).1 w) ^ 2 ≤ S X :=
  calc ((X a b).1 w) ^ 2 ≤ ∑ w', ((X a b).1 w') ^ 2 :=
        Finset.single_le_sum (f := fun w' => ((X a b).1 w') ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ w)
    _ ≤ ∑ b', ∑ w', ((X a b').1 w') ^ 2 := Finset.single_le_sum (f := fun b' => ∑ w', ((X a b').1 w') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    _ ≤ S X := Finset.single_le_sum (f := fun a' => ∑ b', ∑ w', ((X a' b').1 w') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)

theorem entry_le [IsTotallyReal k] (X : Matrix (Fin m) (Fin m) (EE k)) (a b) : ‖X a b‖ ≤ √(S X) := by
  have : IsEmpty {w : InfinitePlace k // w.IsComplex} :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal _)⟩
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => ?_, ?_⟩
  · rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (sq_le_S X a b w)
  · rw [Subsingleton.elim (X a b).2 0, norm_zero]; exact Real.sqrt_nonneg _

theorem norm_le_mul_sqrt_sumSquares [IsTotallyReal k] (X : Matrix (Fin m) (Fin m) (EE k)) : ‖X‖ ≤ m * √(S X) := by
  rw [Matrix.linfty_opNorm_def]
  have : ∀ i ∈ (Finset.univ : Finset (Fin m)), (∑ j, ‖X i j‖₊) ≤ (⟨m * √(S X), by positivity⟩ : NNReal) := fun i _ => by
    refine NNReal.coe_le_coe.1 ?_
    rw [NNReal.coe_sum]
    show _ ≤ (m : ℝ) * √(S X)
    calc ∑ j, (‖X i j‖₊ : ℝ) ≤ ∑ _j : Fin m, √(S X) := Finset.sum_le_sum fun j _ => by rw [coe_nnnorm]; exact entry_le X i j
      _ = m * √(S X) := by simp
  exact (NNReal.coe_le_coe.2 (Finset.sup_le this)).trans_eq rfl

def realComponentRingHom₂ (w : {w : InfinitePlace k // w.IsReal}) : EE k →+* ℝ := (Pi.evalRingHom (fun _ => ℝ) w).comp (RingHom.fst _ _)

theorem sumsq (Y : Matrix (Fin m) (Fin m) ℝ) : ∑ a, ∑ b, (Y a b) ^ 2 = (Y * Yᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply, sq]

theorem S_eq (X : Matrix (Fin m) (Fin m) (EE k)) : S X = ∑ w, ((X.map (realComponentRingHom₂ w)) * (X.map (realComponentRingHom₂ w))ᵀ).trace := by
  rw [show (∑ w, ((X.map (realComponentRingHom₂ w)) * (X.map (realComponentRingHom₂ w))ᵀ).trace) = ∑ w, ∑ a, ∑ b, ((X a b).1 w) ^ 2 from
    Finset.sum_congr rfl fun w _ => (sumsq _).symm]
  unfold S
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem S_conj (o : GL (Fin m) (EE k)) (ho : transposeInverse₃ o = o) (X : Matrix (Fin m) (Fin m) (EE k)) :
    S ((o⁻¹ : GL (Fin m) (EE k)).val * X * o.val) = S X := by
  rw [S_eq, S_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : o.val = o.invᵀ := by
    conv_lhs => rw [← ho]
    rfl
  have e' : (o⁻¹ : GL (Fin m) (EE k)).val = o.valᵀ := by
    show o.inv = _
    rw [e, Matrix.transpose_transpose]
  have hm : ∀ A B : Matrix (Fin m) (Fin m) (EE k), (A * B).map (realComponentRingHom₂ w) = A.map (realComponentRingHom₂ w) * B.map (realComponentRingHom₂ w) :=
    fun A B => Matrix.map_mul
  have h1 : (1 : Matrix (Fin m) (Fin m) (EE k)).map (realComponentRingHom₂ w) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have hPP : o.val.map (realComponentRingHom₂ w) * (o.val.map (realComponentRingHom₂ w))ᵀ = 1 := by
    rw [← Matrix.transpose_map, ← e', ← hm, Units.mul_inv, h1]
  rw [hm, hm, e', Matrix.transpose_map]
  set P := o.val.map (realComponentRingHom₂ w)
  set Y := X.map (realComponentRingHom₂ w)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P Pᵀ, hPP, Matrix.one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
    hPP, Matrix.mul_one]

end infinite

section abstract
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

end abstract
