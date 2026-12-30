import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.PointDescent
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem exists_nonsingular_legendrePointOrZero_ne {κ : Type} [Field κ] [IsAlgClosed κ] {a : κ} (ha : IsLegendreParameter a) {n : ℕ} (L : Fin n → Type)
    [∀ j, Field (L j)] [∀ j, Algebra κ (L j)] (T : ∀ j, PtL a (L j)) :
    ∃ cx cy : κ, (LegendreAffineCurve a).Nonsingular cx cy ∧
      ∀ j, LegendrePointOrZero (algebraMap κ (L j) a) (algebraMap κ (L j) cx) (algebraMap κ (L j) cy) ≠ T j := by
  let B : Set κ := ⋃ j, {c | ∃ Y, HasAffineCoordinates₂ (T j) (algebraMap κ (L j) c) Y}
  have hB : B.Finite := Set.finite_iUnion (fun j => Set.Subsingleton.finite (fun c hc c' hc' => by
    obtain ⟨Y, hY⟩ := hc
    obtain ⟨Y', hY'⟩ := hc'
    exact (algebraMap κ (L j)).injective (co_coords_unique hY hY').1))
  obtain ⟨cx, hcx⟩ := Infinite.exists_notMem_finset (hB.toFinset ∪ {0, 1, a})
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hcx
  obtain ⟨hxB, hx0, hx1, hxa⟩ := hcx
  obtain ⟨cy, hcy⟩ := IsAlgClosed.exists_pow_nat_eq (cx * (cx - 1) * (cx - a)) (by norm_num : 0 < 2)
  have hy0 : cy ≠ 0 := by
    rintro rfl
    have : cx * (cx - 1) * (cx - a) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hx0 (sub_ne_zero.2 hx1)) (sub_ne_zero.2 hxa)
    exact this (by rw [← hcy]; ring)
  have hns : (LegendreAffineCurve a).Nonsingular cx cy := by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
    refine ⟨?_, Or.inr ?_⟩
    · simp only [LegendreAffineCurve]
      linear_combination hcy
    · simp only [LegendreAffineCurve]
      simpa using mul_ne_zero ha.1 hy0
  refine ⟨cx, cy, hns, fun j heq => hxB ?_⟩
  have hn' := (legendre_nonsingular_algHom_iff a (Algebra.ofId κ (L j)) cx cy).2 (by simpa using hns)
  simp only [Algebra.ofId_apply] at hn'
  have hc := legendrePointOrZero_co hn'
  rw [heq] at hc
  exact Set.mem_iUnion.2 ⟨j, _, hc⟩
end PadicSections.G.LocalCurveModels
