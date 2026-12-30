import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.RationalCurves.JordanDecomposition
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.RationalCurves.TorusGaloisDescent

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem exists_curve_semisimple {Y : Matrix (Fin n) (Fin n) ℚ} (h : Squarefree (minpoly ℚ Y)) :
    ∃ P q c, c ≠ 0 ∧ IsCurve Y P q c := by
  classical
  have hint : IsIntegral ℚ Y := IsIntegral.of_finite ℚ Y
  have hmon : (minpoly ℚ Y).Monic := minpoly.monic hint
  have hsep : (minpoly ℚ Y).Separable := PerfectField.separable_iff_squarefree.mpr h
  haveI : IsGalois ℚ (minpoly ℚ Y).SplittingField := IsGalois.of_separable_splitting_field hsep
  obtain ⟨μL, hμL⟩ : ∃ μL : Polynomial (minpoly ℚ Y).SplittingField,
      μL = (minpoly ℚ Y).map (algebraMap ℚ (minpoly ℚ Y).SplittingField) := ⟨_, rfl⟩
  have hμ0 : μL ≠ 0 := by
    rw [hμL]
    exact (hmon.map _).ne_zero
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (minpoly ℚ Y).SplittingField, S = μL.roots.toFinset :=
    ⟨_, rfl⟩
  have hmem : ∀ s, s ∈ S ↔ Polynomial.aeval s (minpoly ℚ Y) = 0 := by
    intro s
    rw [hSdef, Multiset.mem_toFinset, Polynomial.mem_roots hμ0, Polynomial.IsRoot.def, hμL,
      Polynomial.eval_map_algebraMap]
  have hS : ∀ σ : (minpoly ℚ Y).SplittingField ≃ₐ[ℚ] (minpoly ℚ Y).SplittingField,
      ∀ s ∈ S, σ s ∈ S := by
    intro σ s hs
    rw [hmem] at hs ⊢
    have := Polynomial.aeval_algHom_apply
      (σ : (minpoly ℚ Y).SplittingField →ₐ[ℚ] (minpoly ℚ Y).SplittingField) s (minpoly ℚ Y)
    rw [hs, map_zero] at this
    exact this
  have hprod : μL = ∏ r ∈ S, (Polynomial.X - Polynomial.C r) := by
    have hsplit : μL.Splits := by
      rw [hμL]
      exact Polynomial.SplittingField.splits (minpoly ℚ Y)
    have hnd : μL.roots.Nodup := by
      rw [hμL]
      exact Polynomial.nodup_roots (hsep.map)
    rw [Finset.prod_eq_multiset_prod, hSdef, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnd]
    exact hsplit.eq_prod_roots_of_monic (by rw [hμL]; exact hmon.map _)
  have hZ : Polynomial.aeval (Y.map (algebraMap ℚ (minpoly ℚ Y).SplittingField))
      (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) = 0 := by
    rw [← hprod, hμL, Polynomial.aeval_map_algebraMap]
    have := Polynomial.aeval_algHom_apply
      ((Algebra.ofId ℚ (minpoly ℚ Y).SplittingField).mapMatrix :
        Matrix (Fin n) (Fin n) ℚ →ₐ[ℚ] Matrix (Fin n) (Fin n) (minpoly ℚ Y).SplittingField)
      Y (minpoly ℚ Y)
    rw [minpoly.aeval, map_zero, AlgHom.mapMatrix_apply] at this
    exact this
  exact exists_isCurve_of_aeval_prod_X_sub_C_eq_zero S hS Y hZ

end MumfordTateTateForms
