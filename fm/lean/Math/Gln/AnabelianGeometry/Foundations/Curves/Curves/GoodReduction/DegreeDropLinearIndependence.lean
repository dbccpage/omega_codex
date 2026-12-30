import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DefectlessStatements

noncomputable section

universe u

namespace PadicSections
namespace K

open B V Polynomial

theorem RDegDropL_frac {E : Type u} [Field E] {F : Type u} [Field F] [Algebra E F] (x : F)
    (z : IntermediateField.adjoin E ({x} : Set F)) :
    ∃ r s : E[X], aeval x s ≠ 0 ∧ (z : F) = aeval x r / aeval x s := by
  obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_simple_iff (F := E) (α := x) (z : F)).1 z.2
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by rw [h, hs]; simp⟩
  · exact ⟨r, s, hs, h⟩

theorem RDegDropL_lin {E : Type u} [Field E] {F : Type u} [Field F] [Algebra E F] (x : F)
    {m : ℕ} (y : Fin m → F)
    (hP : ∀ p : Fin m → E[X], ∑ j, aeval x (p j) * y j = 0 → ∀ j, p j = 0) :
    LinearIndependent (IntermediateField.adjoin E ({x} : Set F)) y := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  choose r s hs hrs using fun i => RDegDropL_frac x (g i)
  set D : F := ∏ i, aeval x (s i) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => hs i)
  have hgs : ∀ i, (g i : F) * aeval x (s i) = aeval x (r i) := fun i => by
    rw [hrs i, div_mul_cancel₀ _ (hs i)]
  set P : Fin m → E[X] := fun i => r i * ∏ l ∈ Finset.univ.erase i, s l with hPdef
  have hPe : ∀ i, aeval x (P i) = (g i : F) * D := fun i => by
    rw [hD, ← Finset.mul_prod_erase Finset.univ (fun l => aeval x (s l)) (Finset.mem_univ i),
      ← mul_assoc, hgs i, hPdef]
    simp [map_prod]
  have hg' : ∑ i, (g i : F) * y i = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [IntermediateField.smul_def, smul_eq_mul]
  have hsum : ∑ i, aeval x (P i) * y i = 0 := by
    simp_rw [hPe]
    calc ∑ i, (g i : F) * D * y i = D * ∑ i, (g i : F) * y i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [hg', mul_zero]
  have h0 := hP P hsum j
  have : (g j : F) * D = 0 := by rw [← hPe j, h0, map_zero]
  have hgj : (g j : F) = 0 := (mul_eq_zero.1 this).resolve_right hD0
  exact Subtype.ext hgj

end K
end PadicSections
