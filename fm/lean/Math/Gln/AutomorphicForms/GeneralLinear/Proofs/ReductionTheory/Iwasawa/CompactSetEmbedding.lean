import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Iwasawa.DiagonalEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicIwasawaDecomposition₅
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

theorem box_mono {C C' : ℝ} (h : C ≤ C') {x : Ad k} (hx : x ∈ box C) : x ∈ box C' :=
  ⟨hx.1.trans h, hx.2⟩

theorem zero_box {C : ℝ} (h : 0 ≤ C) : (0 : Ad k) ∈ box C :=
  ⟨by simpa using h, fun v => by simp⟩

theorem one_box {C : ℝ} (h : ‖pinf (1 : Ad k)‖ ≤ C) : (1 : Ad k) ∈ box C :=
  ⟨h, fun v => by simp⟩

theorem blockEmbedding_mem_compactSet {m n : ℕ} (hM : MatApi (Ad k) n) (h : m ≤ n) {C : ℝ} (o : G k m) (ho : o ∈ BoundedEntriesSet₂ C) :
    (up h o : G k n) ∈ BoundedEntriesSet₂ (max C ‖pinf (1 : Ad k)‖) := by
  have h0 : (0 : ℝ) ≤ max C ‖pinf (1 : Ad k)‖ := le_max_of_le_right (norm_nonneg _)
  intro i j
  have e1 := (hM.up m h o).2.2.2.2 i j
  have e2 := (hM.up m h o⁻¹).2.2.2.2 i j
  rw [map_inv] at e2
  rw [Units.inv_eq_val_inv, e2, e1]
  constructor
  · split_ifs with c1 c2
    · exact box_mono (le_max_left _ _) (ho _ _).1
    · exact one_box (le_max_right _ _)
    · exact zero_box h0
  · split_ifs with c1 c2
    · have := (ho ⟨i, c1.1⟩ ⟨j, c1.2⟩).2
      rw [Units.inv_eq_val_inv] at this
      exact box_mono (le_max_left _ _) this
    · exact one_box (le_max_right _ _)
    · exact zero_box h0
