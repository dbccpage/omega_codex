import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.IndependentForms
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.GenericDeterminant
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.AlgebraicDescent

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem det_value_matrix_ne_zero_of_generic (hGv : GenericValuesStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (f : Fin C.g → C.F) (L : IntermediateField K Ω) (hfL : ∀ a, f a ∈ C.FunctionSubfieldOver L)
    (hfi : LinearIndependent Ω f) (Q : Fin C.g → C.CurvePlace₂) (hQ : C.IsIndependentGenericPoints L Q) :
    (Matrix.of fun j a => C.vl (Q j) (f a)).det ≠ 0 := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  have hLL : ∀ j, L ≤ L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (Q i) := fun j => le_sup_left
  have hreg : ∀ j a, f a ∈ (Q j).1 := fun j a =>
    ((hGv p K k Ω hp hU C hC (L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (Q i))).2 (Q j)).1.1
      (hQ j) (f a) (FL_monotone C (hLL j) (hfL a))
  have hent : ∀ i j a, i ≠ j →
      C.vl (Q i) (f a) ∈ (L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (Q i)) := by
    intro i j a hij
    have h1 : C.vl (Q i) (f a) ∈ C.ptF L (Q i) :=
      IntermediateField.subset_adjoin K _ (Or.inr ⟨f a, hfL a, hreg i a, rfl⟩)
    have h2 : C.ptF L (Q i) ≤ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (Q i) :=
      le_iSup₂_of_le (f := fun i (_ : i ≠ j) => C.ptF L (Q i)) i hij le_rfl
    exact le_sup_right (a := L) (h2 h1)
  have key : ∀ (n : ℕ) (ρ σ : Fin n → Fin C.g), Function.Injective ρ → Function.Injective σ →
      (Matrix.of fun r b => C.vl (Q (ρ r)) (f (σ b))).det ≠ 0 := by
    intro n
    induction n with
    | zero => intro ρ σ _ _; rw [Matrix.det_fin_zero]; exact one_ne_zero
    | succ n ih =>
      intro ρ σ hρ hσ hdet
      set j0 := ρ 0 with hj0
      set L' : IntermediateField K Ω := L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j0), C.ptF L (Q i) with hL'
      let m : Fin (n + 1) → Ω := fun j => (-1) ^ (j : ℕ) *
        (Matrix.of fun r b => C.vl (Q ((ρ ∘ Fin.succ) r)) (f ((σ ∘ j.succAbove) b))).det
      have hm0 : ∀ j, m j ≠ 0 := fun j =>
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
          (ih _ _ (hρ.comp (Fin.succ_injective _)) (hσ.comp (Fin.succAbove_right_injective)))
      have hmL : ∀ j, m j ∈ L' := by
        intro j
        refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (det_mem_intermediateField_of_forall_mem L' _ fun r b => ?_)
        exact hent _ _ _ (fun h => Fin.succ_ne_zero r (hρ h))
      have hexp : (Matrix.of fun r b => C.vl (Q (ρ r)) (f (σ b))).det =
          ∑ j, m j * C.vl (Q j0) (f (σ j)) := by
        rw [Matrix.det_succ_row_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        have es : (Matrix.of fun r b => C.vl (Q (ρ r)) (f (σ b))).submatrix Fin.succ j.succAbove =
            Matrix.of fun r b => C.vl (Q ((ρ ∘ Fin.succ) r)) (f ((σ ∘ j.succAbove) b)) := by
          ext r b; rfl
        rw [es]
        simp only [m, Matrix.of_apply, hj0]
        ring
      obtain ⟨hhV, hhv⟩ := mem_and_placeValue_sum_smul C hF (Q j0) m (fun j => f (σ j)) (fun j => hreg _ _)
      set h := ∑ j, m j • f (σ j) with hh
      have hv0 : C.vl (Q j0) h = 0 := by rw [hhv, ← hexp]; exact hdet
      have hhFL : h ∈ C.FunctionSubfieldOver L' := by
        refine Subfield.sum_mem _ fun j _ => ?_
        rw [Algebra.smul_def]
        exact Subfield.mul_mem _ (Subfield.subset_closure (Or.inr ⟨m j, hmL j, rfl⟩))
          (FL_monotone C (hLL j0) (hfL (σ j)))
      have hcst : h ∈ algebraMap Ω C.F '' (L' : Set Ω) := by
        by_contra hn
        refine hQ j0 h hhFL hn ⟨hhV, 0, zero_mem _, ?_⟩
        have := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ (Q j0) hhV
        rwa [hv0] at this
      obtain ⟨c, -, hc⟩ := hcst
      have hc0 : c = 0 := by
        have := C.placeValue_algebraMap₂ hF hΩ (Q j0) c
        rw [hc, hv0] at this; exact this.symm
      have hz : ∑ j, m j • f (σ j) = 0 := by rw [← hh, ← hc, hc0, map_zero]
      exact hm0 0 (Fintype.linearIndependent_iff.1 (hfi.comp σ hσ) m hz 0)
  exact key C.g id id Function.injective_id Function.injective_id

theorem independentForms_valueMatrix_invertible_of (hGv : GenericValuesStatement) : IndependentFormsValueMatrixInvertible := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
    h hh hli
  have hk0L : k0 K k Ω ≤ L := le_sup_left.trans hL0
  have hhL : ∀ q, h q ∈ C.FunctionSubfieldOver L := fun q => FL_monotone C hk0L (hh q).2
  refine ⟨fun q j => ?_, ?_⟩
  · have hLL : L ≤ L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (P i) := le_sup_left
    have hreg : h q ∈ (P j).1 :=
      ((hGv p K k Ω hp hU C hC.1 (L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (P i))).2 (P j)).1.1
        (hP j) (h q) (FL_monotone C hLL (hhL q))
    have h1 : C.vl (P j) (h q) ∈ C.ptF (k0 K k Ω) (P j) :=
      IntermediateField.subset_adjoin K _ (Or.inr ⟨h q, (hh q).2, hreg, rfl⟩)
    exact (le_sup_right : (⨆ j, C.ptF (k0 K k Ω) (P j)) ≤ (k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j))
      ((le_iSup (fun j => C.ptF (k0 K k Ω) (P j)) j) h1)
  · have := det_value_matrix_ne_zero_of_generic hGv p K k Ω hp hU C hC.1 h L hhL hli P hP
    rw [← Matrix.det_transpose]
    convert this using 2
    ext j q; rfl

end PadicSections.G.Mv
