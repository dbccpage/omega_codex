import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.IwasawaEntryBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SchwartzBruhat.Majorant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse

namespace GeneralLinearForms.Proofs₂.JacquetWhittakerEstimate
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_mul_entry_le₃ psi_close sup_close unipotent_diagonal_conj₂)
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_inv diagonalGL_map_mul)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_entry_le_one_of_mem_maximalCompact₃ (hb : AdeleComponentProperties k) (u : Pl k) {x : GL (Fin n) (u.adicCompletion k)} (hx : x ∈ KO u n) (a b : Fin n) : ‖x.val a b‖ ≤ 1 := by
  obtain ⟨z, rfl⟩ := hx
  exact ((hb.nrm u _).1).2 (z.val a b).2

theorem yb (hb : AdeleComponentProperties k) (u : Pl k) (g y κ : GL (Fin n) (u.adicCompletion k)) (T : Fin n → (u.adicCompletion k)ˣ) {B : ℝ} (hB : 0 ≤ B)
    (hκ : κ ∈ KO u n) (hy : Uni y) (e : g = y * dg T * κ) (h1 : ∀ a b, ‖g.val a b‖ ≤ B) (h2 : ∀ a b, ‖(g⁻¹).val a b‖ ≤ B) (a b : Fin n) :
    ‖y.val a b‖ ≤ B * B := by
  have e1 : y * dg T = g * κ⁻¹ := by rw [e]; group
  have e2 : (dg T)⁻¹ * y⁻¹ = κ * g⁻¹ := by rw [e]; group
  have b1 : ‖y.val a b * (T b).val‖ ≤ B := by
    have : (y * dg T).val a b = y.val a b * (T b).val := by
      have h2 : (dg T : GL (Fin n) (u.adicCompletion k)).val = diagonal fun i => (T i).val := rfl
      rw [Units.val_mul, h2, mul_diagonal]
    rw [← this, e1, Units.val_mul]
    simpa using norm_mul_entry_le₃ hb u g.val (κ⁻¹).val hB zero_le_one h1 (norm_entry_le_one_of_mem_maximalCompact₃ hb u (inv_mem hκ)) a b
  have b2 : ‖((T b)⁻¹ : (u.adicCompletion k)ˣ).val‖ ≤ B := by
    have : ((dg T)⁻¹ * y⁻¹).val b b = ((T b)⁻¹ : (u.adicCompletion k)ˣ).val := by
      have h2 : ((dg T)⁻¹ : GL (Fin n) (u.adicCompletion k)).val = diagonal fun i => ((T i)⁻¹ : (u.adicCompletion k)ˣ).val := rfl
      rw [Units.val_mul, h2, diagonal_mul, uni_inv hy b b le_rfl, if_pos rfl, mul_one]
    rw [← this, e2, Units.val_mul]
    simpa using norm_mul_entry_le₃ hb u κ.val (g⁻¹).val zero_le_one hB (norm_entry_le_one_of_mem_maximalCompact₃ hb u hκ) h2 b b
  have : y.val a b = (y.val a b * (T b).val) * ((T b)⁻¹ : (u.adicCompletion k)ˣ).val := by rw [mul_assoc, Units.mul_inv, mul_one]
  rw [this, norm_mul]
  exact mul_le_mul b1 b2 (norm_nonneg _) hB

theorem bdd (u : Pl k) (C : Set (GL (Fin n) (u.adicCompletion k))) (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ C, ∀ a b, ‖g.val a b‖ ≤ B ∧ ‖(g⁻¹).val a b‖ ≤ B := by
  have c1 : ∀ a b : Fin n, Continuous fun g : GL (Fin n) (u.adicCompletion k) => g.val a b := fun a b =>
    Continuous.matrix_elem Units.continuous_val a b
  have c2 : ∀ a b : Fin n, Continuous fun g : GL (Fin n) (u.adicCompletion k) => (g⁻¹).val a b := fun a b =>
    Continuous.matrix_elem Units.continuous_coe_inv a b
  have cf : Continuous fun g : GL (Fin n) (u.adicCompletion k) => ∑ a, ∑ b, (‖g.val a b‖ + ‖(g⁻¹).val a b‖) :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (c1 a b).norm.add (c2 a b).norm
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun g hg a b => ?_⟩
  have h1 : ‖g.val a b‖ + ‖(g⁻¹).val a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖(g⁻¹).val a b‖) :=
    (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖(g⁻¹).val a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖(g⁻¹).val a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
  have h2 := (le_abs_self _).trans (hB g hg)
  have h3 := le_max_left B 0
  have := norm_nonneg (g.val a b)
  have := norm_nonneg ((g⁻¹).val a b)
  constructor <;> linarith

theorem nx (hb : AdeleComponentProperties k) (u : Pl k) (x : u.adicCompletion k) (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  apply le_antisymm
  · have := ((hb.nrm u (x - 1)).2.2 1).2
    rw [sub_add_cancel, norm_one, max_eq_right h.le] at this; exact this
  · have := ((hb.nrm u x).2.2 (-(x - 1))).2
    rw [norm_neg, show x + -(x - 1) = 1 by ring, norm_one] at this
    rcases le_max_iff.1 this with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 h)

theorem partialScalar_eq_diagonal {R : Type} [CommRing R] (i : ℕ) (x : Rˣ) : (blockScalarDiagonal i x : GL (Fin n) R) = dg fun j : Fin n => if j.val < i then x else 1 := by
  apply Units.ext
  show diagonal _ = diagonal _
  congr 1; ext a; by_cases h : a.val < i <;> simp [h]

theorem move {G : Type} [Group G] (P D S y κ : G) (h : S * D = D * S) :
    P * D * (y * S * κ) = (P * D * y * (P * D)⁻¹) * (P * S * κ) * (κ⁻¹ * D * κ⁻¹⁻¹) := by
  have : (P * D * y * (P * D)⁻¹) * (P * S * κ) * (κ⁻¹ * D * κ⁻¹⁻¹) = P * D * y * D⁻¹ * (S * D) * κ := by group
  rw [this, h]; group

end GeneralLinearForms.Proofs₂.JacquetWhittakerEstimate
