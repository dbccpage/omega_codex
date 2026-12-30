import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Help

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalMatrixCount
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem entry (t : Fin m → (Ad k)ˣ) (γ : GL (Fin m) k) (a b : Fin m) :
    ((dg t)⁻¹ * rat γ * dg t : G k m).val a b = ((t a)⁻¹ : (Ad k)ˣ).val * algebraMap k (Ad k) (γ.val a b) * (t b).val := by
  simp [Units.val_mul, dg, Matrix.mul_diagonal, Matrix.diagonal_mul, rat]

theorem realIdele_zero₂ (A : AdeleComponentProperties k) (L : IdeleLogNormProperties k) : zr k 0 = 1 := by
  apply Units.ext
  apply A.ext
  · rw [(L.zr 0).2.1]; simp
  · intro v; rw [(L.zr 0).2.2 v]; simp

theorem realIdele_inv (A : AdeleComponentProperties k) (L : IdeleLogNormProperties k) (x : ℝ) : (zr k x)⁻¹ = zr k (-x) := by
  rw [eq_comm, eq_inv_iff_mul_eq_one, ← L.zr'.2, neg_add_cancel, realIdele_zero₂ A L]

theorem coord_bound (k : Type) [Field k] [NumberField k] : ∃ A0 : ℝ, 0 ≤ A0 ∧ ∀ (y : EE k) i,
    |(mixedEmbedding.latticeBasis k).repr y i| ≤ A0 * ‖y‖ := by
  refine ⟨∑ i, ‖LinearMap.toContinuousLinearMap ((mixedEmbedding.latticeBasis k).coord i)‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun y i => ?_⟩
  have h1 := (LinearMap.toContinuousLinearMap ((mixedEmbedding.latticeBasis k).coord i)).le_opNorm y
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Real.norm_eq_abs] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := fun j => ‖LinearMap.toContinuousLinearMap ((mixedEmbedding.latticeBasis k).coord j)‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ i)

theorem coord_int (o : 𝓞 k) (i : Module.Free.ChooseBasisIndex ℤ (𝓞 k)) :
    (integralBasis k).repr (o : k) i = (((RingOfIntegers.basis k).repr o i : ℤ) : ℚ) :=
  integralBasis_repr_apply k o i

theorem coord_real (x : k) (i : Module.Free.ChooseBasisIndex ℤ (𝓞 k)) :
    (mixedEmbedding.latticeBasis k).repr (mixedEmbedding k x) i = ((integralBasis k).repr x i : ℝ) :=
  mixedEmbedding.latticeBasis_repr_apply k x i
end

end GeneralLinearForms.Proofs₂.RationalMatrixCount
