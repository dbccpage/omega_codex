import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.RootsInTower
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B HR

theorem ratFunc_X_sub_algebraMap_ne_zero₂ {k : Type} [Field k] (x : k) :
    (RatFunc.X - algebraMap k (RatFunc k) x) ≠ 0 := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (Polynomial.X_sub_C_ne_zero x)

theorem X_sub_cusp_mem_twUSet {k : Type} [Field k] [IsAlgClosed k] (l c : ℕ) {n : ℕ}
    {a : Fin n → Option k} (i2 : Fin n) (h2 : a i2 = none) (i : Fin n) {x : k}
    (hx : a i = some x) :
    Units.mk0 _ (ratFunc_X_sub_algebraMap_ne_zero₂ x) ∈ twUSet k (RatFunc k) (ptS a) (l ^ c) := by
  have hF : IsFunField k (RatFunc k) := ratFunc_isFunField k
  obtain ⟨-, hU, hDv, -⟩ := PadicSections.V.CBaseT_base k (RatFunc k) hF
  obtain ⟨D, hD⟩ := hDv _ (ratFunc_X_sub_algebraMap_ne_zero₂ x)
  refine ⟨D, hD, fun V hV => ?_⟩
  have hVx : ¬ OverPt (a i) V := fun h => hV ⟨i, h⟩
  have hVi : ¬ OverPt (a i2) V := fun h => hV ⟨i2, h⟩
  rw [hx] at hVx
  rw [h2] at hVi
  simp only [OverPt, not_lt] at hVx hVi
  have hX : RatFunc.X ∈ V.1 := (V.1.valuation_le_one_iff _).1 hVi
  have hc : algebraMap k (RatFunc k) x ∈ V.1 := V.2.1 x
  have h1 : V.1.valuation (RatFunc.X - algebraMap k (RatFunc k) x) = 1 :=
    le_antisymm ((V.1.valuation_le_one_iff _).2 (V.1.sub_mem hX hc)) hVx
  obtain ⟨t, ht⟩ := hU V
  have h := hD V t ht
  rw [h1] at h
  have h0 : D V = 0 :=
    (zpow_eq_one_iff_right₀ zero_le (ne_of_lt ht.1)).1 h.symm
  rw [h0]
  exact dvd_zero _

theorem exists_pow_eq_tM_sub_cM {k : Type} [Field k] [IsAlgClosed k] {l n : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) {a : Fin n → Option k} (i2 : Fin n) (h2 : a i2 = none) (i : Fin n)
    {x : k} (hx : a i = some x) (c : ℕ) :
    ∃ r : MarkedLineTower l a, r ^ (l ^ c) = tM l a - cM l a x := by
  obtain ⟨y0, hmem, hy0⟩ := exists_root_mem_tower_of_mem_kummerUnits (A := AlgebraicClosure (RatFunc k))
    (inferInstance : IsAlgClosed k) inferInstance (ratFunc_isFunField k) (ptS a) hl hlk c
    (Units.mk0 _ (ratFunc_X_sub_algebraMap_ne_zero₂ x)) (X_sub_cusp_mem_twUSet l c i2 h2 i hx)
  refine ⟨⟨y0, hmem⟩, Subtype.ext ?_⟩
  simp only [Units.val_mk0] at hy0
  simp [tM, cM, hy0, map_sub]

end G
end PadicSections

end
