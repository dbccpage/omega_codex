import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetMeasurability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem vec_finProdFinEquiv {R : Type} (x : Matrix (Fin n) (Fin n) R) (a b : Fin n) : MatrixZetaIntegrals.vec x (finProdFinEquiv (a, b)) = x a b := by
  unfold MatrixZetaIntegrals.vec
  have h := finProdFinEquiv.symm_apply_apply (a, b)
  have h1 : (finProdFinEquiv (a, b)).divNat = a := congrArg Prod.fst h
  have h2 : (finProdFinEquiv (a, b)).modNat = b := congrArg Prod.snd h
  rw [h1, h2]

theorem gvE (u : Pl k) (y : G k n) (a b : Fin n) : (gv u y).val a b = pv u (y.val a b) := rfl
theorem infinitePart_apply_entry (y : G k n) (a b : Fin n) : (glInfiniteComponent y).val a b = pinf (y.val a b) := rfl

theorem localMatrix_vec_eq (v : Pl k) (y : G k n) : mv v (MatrixZetaIntegrals.vec y.val) = (gv v y).val := by
  funext a b; simp only [mv, vec_finProdFinEquiv, gvE]

theorem localMatrix_vec_transpose_eq (v : Pl k) (y : G k n) : mv v (MatrixZetaIntegrals.vec y.valᵀ) = fun a b => (gv v y).val b a := by
  funext a b; simp only [mv, vec_finProdFinEquiv, gvE, Matrix.transpose_apply]

theorem component_mul_local_eq_of_ne (hcmp : AdelicAnalysis.St_cmp) (v : Pl k) (y : G k n) (x : GL (Fin n) (v.adicCompletion k)) :
    (∀ a b, pinf ((y * finitePlaceEmbedding v x).val a b) = pinf (y.val a b)) ∧ ∀ u ≠ v, ∀ a b, pv u ((y * finitePlaceEmbedding v x).val a b) = pv u (y.val a b) := by
  obtain ⟨h1, -, h3⟩ := (hcmp k n).jF v x
  constructor
  · intro a b
    rw [← infinitePart_apply_entry, ← infinitePart_apply_entry, map_mul, h1, mul_one]
  · intro u hu a b
    rw [← gvE, ← gvE, map_mul, h3 u hu, mul_one]

theorem vec_mul_local_invariant (hcmp : AdelicAnalysis.St_cmp) (v : Pl k) (Θ : (Fin (n * n) → Ad k) → ℂ) (hΘ : Nov v Θ) (y : G k n) (x : GL (Fin n) (v.adicCompletion k)) :
    Θ (MatrixZetaIntegrals.vec (y * finitePlaceEmbedding v x).val) = Θ (MatrixZetaIntegrals.vec y.val) ∧ Θ (MatrixZetaIntegrals.vec (y * finitePlaceEmbedding v x).valᵀ) = Θ (MatrixZetaIntegrals.vec y.valᵀ) := by
  obtain ⟨h1, h2⟩ := component_mul_local_eq_of_ne hcmp v y x
  constructor
  · apply hΘ
    · funext i; exact h1 _ _
    · intro u hu i; exact h2 u hu _ _
  · apply hΘ
    · funext i; exact h1 _ _
    · intro u hu i; exact h2 u hu _ _

theorem testFunction_independent_of_place (v : Pl k) (T : Finset (Pl k)) (hv : v ∉ T) (N a : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℝ) : Nov v (ThV v T N a b) := by
  intro x x' h1 h2
  unfold ThV
  have e1 : (∀ u ≠ v, ∀ i, ‖pv u (x i - MatrixZetaIntegrals.vec 1 i)‖ ≤ ‖pv u N.val‖) ↔ (∀ u ≠ v, ∀ i, ‖pv u (x' i - MatrixZetaIntegrals.vec 1 i)‖ ≤ ‖pv u N.val‖) := by
    refine forall_congr' fun u => forall_congr' fun hu => forall_congr' fun i => ?_
    rw [map_sub, map_sub, h2 u hu i]
  have e2 : ∑ u ∈ T, ev u (pv u (a.val * ((x - MatrixZetaIntegrals.vec 1) ⬝ᵥ MatrixZetaIntegrals.vec 1))) = ∑ u ∈ T, ev u (pv u (a.val * ((x' - MatrixZetaIntegrals.vec 1) ⬝ᵥ MatrixZetaIntegrals.vec 1))) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    congr 1
    simp only [map_mul, dotProduct, map_sum, Pi.sub_apply, map_sub, h2 u huv]
  simp only [e1, e2, h1]

end GeneralLinearForms.Proofs₂.GodementJacquetMeasurability
