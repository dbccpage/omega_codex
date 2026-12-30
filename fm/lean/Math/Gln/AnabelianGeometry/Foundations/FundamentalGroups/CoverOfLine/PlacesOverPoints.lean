import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.GaloisIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

variable {k k1 : Type} [Field k] [Field k1] [IsAlgClosed k]
variable (l : ℕ) {n n1 : ℕ} (b : Fin n → Option k) (b1 : Fin n1 → Option k1) (th : k1 ≃+* k)
    (z : MarkedLineTower l b) (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z}))
    (Th : MarkedLineTower l b1 ≃+* MarkedLineTower l b)
    (hφ : ∀ y : RatFunc k1, Th (algebraMap (RatFunc k1) (MarkedLineTower l b1) y) = ratFuncToTower l b th z ht y)

include hφ

theorem comap_towerEquiv_symm_comap_eq (W' : ValuationSubring (MarkedLineTower l b1)) :
    (W'.comap Th.symm.toRingHom).comap (ratFuncToTower l b th z ht) =
      W'.comap (algebraMap (RatFunc k1) (MarkedLineTower l b1)) := by
  ext y
  simp only [ValuationSubring.mem_comap]
  rw [← hφ]
  simp

theorem const_mem_comap_towerEquiv_symm (W' : towerPlace k1 (RatFunc k1) (AlgebraicClosure (RatFunc k1)) l (ptS b1)) (c : k) :
    cM l b c ∈ W'.1.comap Th.symm.toRingHom := by
  have h := hφ (algebraMap k1 (RatFunc k1) (th.symm c))
  have hC : ratFuncToTower l b th z ht (algebraMap k1 (RatFunc k1) (th.symm c)) = cM l b c := by
    have := RingHom.congr_fun (ratFuncToTower_C l b th z ht) (th.symm c)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply] at this
    exact this
  rw [hC] at h
  rw [ValuationSubring.mem_comap, ← h]
  simpa using W'.2.2 (th.symm c)

theorem overPt_iff_hasValue_comap (W' : towerPlace k1 (RatFunc k1) (AlgebraicClosure (RatFunc k1)) l (ptS b1)) (j : Fin n1) :
    twOverSet k1 (RatFunc k1) {V | OverPt (b1 j) V} _ W'.1 ↔
      hasValueAtValuationRing l b z (W'.1.comap Th.symm.toRingHom) (Option.map th (b1 j)) := by
  constructor
  · rintro ⟨V, hV, hWV⟩
    exact (hasValueAtValuationRing_over l b th z ht _ V (by rw [← hWV, comap_towerEquiv_symm_comap_eq l b b1 th z ht Th hφ]) (b1 j)).1 hV
  · intro hx
    obtain ⟨hc1, hne1⟩ := comap_place_isPlace_of_value l b th z ht _ (const_mem_comap_towerEquiv_symm l b b1 th z ht Th hφ W') (b1 j) hx
    let P1 : HPlace k1 (RatFunc k1) := ⟨_, hc1, hne1⟩
    exact ⟨P1, (hasValueAtValuationRing_over l b th z ht _ P1 rfl (b1 j)).2 hx,
      (comap_towerEquiv_symm_comap_eq l b b1 th z ht Th hφ W'.1).symm⟩

omit hφ in
theorem key_mem_comap_iff_line_cover (W : ValuationSubring (MarkedLineTower l b)) (x : RatFunc k) :
    x ∈ W.comap (algebraMap (RatFunc k) (MarkedLineTower l b)) ↔
      (ratFuncEquivFixedField l b th z ht).symm (algebraMap (RatFunc k) (towerLayerField (lineCoverFixingSubgroup l b z)) x) ∈
        W.comap (ratFuncToTower l b th z ht) := by
  simp only [ValuationSubring.mem_comap]
  show _ ↔ (((ratFuncEquivFixedField l b th z ht) ((ratFuncEquivFixedField l b th z ht).symm _) : towerLayerField (lineCoverFixingSubgroup l b z)) : MarkedLineTower l b) ∈ W
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem twOverSet_iff_of_eq_comap
    (h1 : ∀ j, ∃ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
      twOverSet k (RatFunc k) (ptS b) _ W.1 ∧ hasValueAtValuationRing l b z W.1 (Option.map th (b1 j)))
    (h2 : ∀ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
      twOverSet k (RatFunc k) (ptS b) _ W.1 → ∃ j, hasValueAtValuationRing l b z W.1 (Option.map th (b1 j)))
    (W' : towerPlace k1 (RatFunc k1) (AlgebraicClosure (RatFunc k1)) l (ptS b1))
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b))
    (hW : W.1 = W'.1.comap Th.symm.toRingHom) :
    twOverSet k1 (RatFunc k1) (ptS b1) _ W'.1 ↔ twOverSet k (RatFunc k) (ptS b) _ W.1 := by
  constructor
  · rintro ⟨V, ⟨j, hVj⟩, hWV⟩
    have hx : hasValueAtValuationRing l b z W.1 (Option.map th (b1 j)) := by
      rw [hW]; exact (overPt_iff_hasValue_comap l b b1 th z ht Th hφ W' j).1 ⟨V, hVj, hWV⟩
    obtain ⟨W0, ⟨V0, hV0, hW0V0⟩, hx0⟩ := h1 j
    obtain ⟨hc1, hne1⟩ := comap_place_isPlace_of_value l b th z ht W.1 W.2.2 (b1 j) hx
    obtain ⟨hc0, hne0⟩ := comap_place_isPlace_of_value l b th z ht W0.1 W0.2.2 (b1 j) hx0
    let P1 : HPlace k1 (RatFunc k1) := ⟨_, hc1, hne1⟩
    let P0 : HPlace k1 (RatFunc k1) := ⟨_, hc0, hne0⟩
    have hE : P1 = P0 := place_eq_of_overPt (b1 j) P1 P0
      ((hasValueAtValuationRing_over l b th z ht _ P1 rfl (b1 j)).2 hx)
      ((hasValueAtValuationRing_over l b th z ht _ P0 rfl (b1 j)).2 hx0)
    have hE' : W.1.comap (ratFuncToTower l b th z ht) = W0.1.comap (ratFuncToTower l b th z ht) :=
      congrArg Subtype.val hE
    refine ⟨V0, hV0, ?_⟩
    rw [← hW0V0]
    ext x
    rw [key_mem_comap_iff_line_cover l b th z ht, key_mem_comap_iff_line_cover l b th z ht, hE']
  · rintro hov
    obtain ⟨j, hj⟩ := h2 W hov
    rw [hW] at hj
    obtain ⟨V, hV, hWV⟩ := (overPt_iff_hasValue_comap l b b1 th z ht Th hφ W' j).2 hj
    exact ⟨V, ⟨j, hV⟩, hWV⟩

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
