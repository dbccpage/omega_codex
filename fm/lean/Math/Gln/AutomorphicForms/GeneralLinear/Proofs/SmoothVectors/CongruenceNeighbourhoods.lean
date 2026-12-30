import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.TranslateDifferenceBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}
def mb (A : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (r : ℝ) : Prop := ∀ a b, ‖A a b‖ ≤ r
theorem mb.add {A B : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {r} (h : mb A r) (h' : mb B r) : mb (A + B) r := fun a b =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a b) (h' a b))
theorem mb.mul {A B : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {r s} (h : mb A r) (h' : mb B s) : mb (A * B) (r * s) := fun a b =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ((norm_nonneg _).trans (h a b)) ((norm_nonneg _).trans (h' a b)))
    fun c _ => norm_mul_le_of_le (h a c) (h' c b)
theorem mb.neg {A : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {r} (h : mb A r) : mb (-A) r := fun a b => (norm_neg _).trans_le (h a b)
theorem mb.mono {A : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {r s} (h : mb A r) (e : r ≤ s) : mb A s := fun a b => (h a b).trans e
theorem matrixBound_one_one : mb (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) 1 := fun a b => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem near_one (S : Set (Pl k)) (M) : Near S 0 M (1 : G k n) :=
  ⟨by simp, fun v _ => map_one _, fun v => by simp [one_mem]⟩
theorem infinite_component_eq_one_of_near_zero {S : Set (Pl k)} {M} {y : G k n} (h : Near S 0 M y) : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))
theorem near_mul (C : AdelicGLComponentProperties k n) {S : Set (Pl k)} {M ε} {x y : G k n} (h : Near S 0 M x) (h' : Near S ε M y) : Near S ε M (x * y) :=
  ⟨by simpa [infinite_component_eq_one_of_near_zero h] using h'.1, fun v e => by simp [h.2.1 v e, h'.2.1 v e], fun v => by
    rw [map_mul, Units.val_mul, show (gv v x).val * (gv v y).val - 1 = ((gv v x).val - 1) * (gv v y).val + ((gv v y).val - 1) by
      noncomm_ring]
    exact ⟨mul_mem (h.2.2 v).1 (h'.2.2 v).1, mb.add (mul_one ‖pv v M.val‖ ▸ mb.mul (h.2.2 v).2
      fun a b => ((C.ko v _).1 (h'.2.2 v).1 a b).1) (h'.2.2 v).2⟩⟩
theorem near_inv (C : AdelicGLComponentProperties k n) {S : Set (Pl k)} {M} {x : G k n} (h : Near S 0 M x) : Near S 0 M x⁻¹ :=
  ⟨by simp [infinite_component_eq_one_of_near_zero h], fun v e => by simp [h.2.1 v e], fun v => by
    rw [map_inv, show ((gv v x)⁻¹).val - 1 = -(((gv v x).val - 1) * ((gv v x)⁻¹).val) by rw [sub_mul, Units.mul_inv, one_mul, neg_sub]]
    exact ⟨inv_mem (h.2.2 v).1, mb.neg (mul_one ‖pv v M.val‖ ▸ mb.mul (h.2.2 v).2 fun a b => ((C.ko v _).1 (h.2.2 v).1 a b).2)⟩⟩

end GeneralLinearForms.Proofs₂.NearIdentityTestVectors
