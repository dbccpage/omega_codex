import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Level.KernelAdditiveCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantMeasureTestFunction
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.Proofs₂.InvariantMeasureUnfolding
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_mul uni_inv)
open GeneralLinearForms.Proofs₂.LevelKernel₂ (ent)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def LevelIdentityNeighbourhood (M : (Ad k)ˣ) : Set (G k n) := {y | y ∈ LevelNeighbourhood M ∧ ‖(glInfiniteComponent y).val - 1‖ < 1 / 2}
def UnipotentSaturatedNeighbourhood (M : (Ad k)ˣ) : Set (G k n) := {g | ∃ y : G k n, Uni y ∧ y * g ∈ LevelIdentityNeighbourhood M}

theorem open_V (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) : IsOpen (LevelIdentityNeighbourhood M : Set (G k n)) :=
  (open_H C M).inter (isOpen_lt (((Units.continuous_val.comp C.cont.1).sub continuous_const).norm) continuous_const)

theorem open_S (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) : IsOpen (UnipotentSaturatedNeighbourhood M : Set (G k n)) := by
  have : (UnipotentSaturatedNeighbourhood M : Set (G k n)) = ⋃ (y : G k n) (_ : Uni y), (fun g => y * g) ⁻¹' LevelIdentityNeighbourhood M := by
    ext g; simp [UnipotentSaturatedNeighbourhood]
  rw [this]
  exact isOpen_iUnion fun y => isOpen_iUnion fun _ => (open_V C M).preimage (continuous_const.mul continuous_id)

theorem inv_S (M : (Ad k)ˣ) {z : G k n} (hz : Uni z) (g : G k n) : z * g ∈ UnipotentSaturatedNeighbourhood M ↔ g ∈ UnipotentSaturatedNeighbourhood M :=
  ⟨fun ⟨y, hy, h⟩ => ⟨y * z, uni_mul hy hz, by rwa [mul_assoc]⟩,
   fun ⟨y, hy, h⟩ => ⟨y * z⁻¹, uni_mul hy (uni_inv hz), by rwa [mul_assoc, inv_mul_cancel_left]⟩⟩

theorem V_near (C : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} (y σ : G k n) (h : Near Set.univ 0 M σ) : y * σ ∈ LevelIdentityNeighbourhood M ↔ y ∈ LevelIdentityNeighbourhood M := by
  show _ ∧ _ ↔ _ ∧ _
  rw [mem_near C _ _ h, map_mul, infinite_part_eq_one_of_near_zero h, mul_one]

theorem S_near (C : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} (g σ : G k n) (h : Near Set.univ 0 M σ) : g * σ ∈ UnipotentSaturatedNeighbourhood M ↔ g ∈ UnipotentSaturatedNeighbourhood M :=
  exists_congr fun y => and_congr_right fun _ => by rw [← mul_assoc, V_near C _ _ h]

theorem dec {M : (Ad k)ˣ} {g : G k n} (h : g ∈ UnipotentSaturatedNeighbourhood M) :
    ∃ (y : G k n) (x : GL (Fin n) (EE k)) (σ : G k n), Uni y ∧ Near Set.univ 0 M σ ∧ g = y * jE x * σ := by
  obtain ⟨y, hy, h⟩ := h
  exact ⟨y⁻¹, glInfiniteComponent (y * g), fn (y * g), uni_inv hy, h.1, by rw [mul_assoc, jE_ginf_mul_fn, inv_mul_cancel_left]⟩

theorem uni_one : Uni (1 : G k n) := fun a b _ => by simp [one_apply]

theorem V_sub (M : (Ad k)ˣ) : (LevelIdentityNeighbourhood M : Set (G k n)) ⊆ UnipotentSaturatedNeighbourhood M := fun g h => ⟨1, uni_one, by rwa [one_mul]⟩

theorem near_V (C : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} {ε : ℝ} (hε : ε < 1 / 2) {y : G k n} (h : Near Set.univ ε M y) : y ∈ LevelIdentityNeighbourhood M :=
  ⟨⟨by rw [ginf_fn_eq_one C]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => by rw [gv_fn_eq C]; exact h.2.2 v⟩,
    lt_of_le_of_lt h.1 hε⟩

theorem norm_inv_le_of_norm_sub_one_le_half (X : GL (Fin n) (EE k)) (h : ‖X.val - 1‖ ≤ 1 / 2) :
    ‖X.inv‖ ≤ 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2 := by
  have e : X.inv = 1 - (X.val - 1) * X.inv := by rw [sub_mul, X.val_inv, one_mul]; abel
  have h1 : ‖X.inv‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + ‖X.val - 1‖ * ‖X.inv‖ := by
    conv_lhs => rw [e]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
  have h2 : ‖X.val - 1‖ * ‖X.inv‖ ≤ 1 / 2 * ‖X.inv‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
  linarith

theorem norm_val_le_of_norm_sub_one_le_half (X : GL (Fin n) (EE k)) (h : ‖X.val - 1‖ ≤ 1 / 2) :
    ‖X.val‖ ≤ 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2 := by
  have e : X.val = 1 + (X.val - 1) := by abel
  have h1 : ‖X.val‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + ‖X.val - 1‖ := by
    conv_lhs => rw [e]
    exact norm_add_le _ _
  have := norm_nonneg (1 : Matrix (Fin n) (Fin n) (EE k))
  linarith

theorem levelIdentityNeighbourhood_subset_Om (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) :
    (LevelIdentityNeighbourhood M : Set (G k n)) ⊆ BoundedEntriesSet₂ (2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2) := by
  intro y hy a b
  have hk : ∀ v, gv v y ∈ KO v n := fun v => by have := (hy.1.2.2 v).1; rwa [gv_fn_eq C] at this
  exact ⟨⟨(ent (glInfiniteComponent y).val a b).trans (norm_val_le_of_norm_sub_one_le_half _ hy.2.le), fun v => ((C.ko v _).1 (hk v) a b).1⟩,
    ⟨(ent (glInfiniteComponent y).inv a b).trans (norm_inv_le_of_norm_sub_one_le_half _ hy.2.le), fun v => ((C.ko v _).1 (hk v) a b).2⟩⟩

end GeneralLinearForms.Proofs₂.InvariantMeasureTestFunction
