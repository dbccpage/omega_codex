import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRochDuality.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

universe u

namespace PadicSections
namespace K

open B

theorem sumSpace_eq_top_of_step (hM : MemOrderBoundedSubmodules.{u}) (hS : OrderBoundedSumAddPlace.{u}) : OrderBoundedSumTopOfLargeDegree.{u} := by
  classical
  intro hBase hRRs k F _ _ _ _ hFF g hg P0 D hD
  obtain ⟨-, -, hDiv, -, -, hDeg1, -⟩ := hBase k F hFF
  have hdeg : ∀ n : ℕ, HDiv.deg (D + Finsupp.single P0 (n : ℤ)) = HDiv.deg D + n := by
    intro n; rw [V.CPMove_deg_add, V.CPMove_deg_single, hDeg1]; simp
  have hT : ∀ n : ℕ, OrderBoundedSumSubmodule P0 (D + Finsupp.single P0 (n : ℤ)) = OrderBoundedSumSubmodule P0 D := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : D + Finsupp.single P0 ((n + 1 : ℕ) : ℤ) =
          (D + Finsupp.single P0 (n : ℤ)) + Finsupp.single P0 1 := by
        rw [add_assoc, ← Finsupp.single_add]; push_cast; rfl
      have e1 := hRRs k F hFF g hg (D + Finsupp.single P0 (n : ℤ)) (by rw [hdeg]; omega)
      have hd2 : HDiv.deg ((D + Finsupp.single P0 (n : ℤ)) + Finsupp.single P0 1) =
          HDiv.deg D + n + 1 := by
        rw [← hsplit, hdeg]; push_cast; ring
      have e2 := hRRs k F hFF g hg ((D + Finsupp.single P0 (n : ℤ)) + Finsupp.single P0 1)
        (by rw [hd2]; omega)
      rw [hd2] at e2
      rw [hdeg] at e1
      rw [hsplit, (hS hBase k F hFF P0 _).1 (by omega), ih]
  rw [eq_top_iff]
  intro f _
  by_cases hf : f = 0
  · rw [hf]; exact Submodule.zero_mem _
  obtain ⟨E, hE⟩ := hDiv f hf
  rw [← hT (-(D P0) - E P0).toNat]
  apply Submodule.mem_sup_right
  rw [(hM k F P0 _).2.1]
  intro t ht
  have hpos := PadicSections.K.RiemannRochSubspace₂.unif_val_pos P0 ht
  rw [hE P0 t ht, Finsupp.add_apply, Finsupp.single_eq_same]
  exact zpow_le_zpow_right_of_le_one₀ hpos ht.1.le (by omega)

end K
end PadicSections
