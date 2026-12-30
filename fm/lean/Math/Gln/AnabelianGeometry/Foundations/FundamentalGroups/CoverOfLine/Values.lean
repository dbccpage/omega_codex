import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.AlgebraicClosures
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlaceOfPointInjective

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

def hasValueAtVia {F k : Type} [Field F] [Field k] (W : ValuationSubring F) (ι : k →+* F) (y : F) :
    Option k → Prop
  | some c => W.valuation (y - ι c) < 1
  | none => y ∉ W

theorem hasValueAtVia_map {F E k : Type} [Field F] [Field E] [Field k] (φ : F →+* E)
    {P : ValuationSubring F} {Q : ValuationSubring E} (h : Q.comap φ = P) (ι : k →+* F) (y : F)
    (x : Option k) : hasValueAtVia Q (φ.comp ι) (φ y) x ↔ hasValueAtVia P ι y x := by
  cases x with
  | none => exact not_congr (map_mem_iff_of_comap_eq φ h y)
  | some c =>
    show Q.valuation (φ y - φ (ι c)) < 1 ↔ P.valuation (y - ι c) < 1
    rw [← map_sub]; exact valuation_map_lt_one_iff_of_comap_eq₃ φ h _

theorem hasValueAtVia_th {F k k1 : Type} [Field F] [Field k] [Field k1] (W : ValuationSubring F)
    (ι : k →+* F) (th : k1 ≃+* k) (y : F) (x : Option k1) :
    hasValueAtVia W (ι.comp th.toRingHom) y x ↔ hasValueAtVia W ι y (Option.map th x) := by
  cases x <;> rfl

theorem hasValueAtValuationRing_iff {k : Type} [Field k] (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b)
    (W : ValuationSubring (MarkedLineTower l b)) (x : Option k) :
    hasValueAtValuationRing l b z W x ↔ hasValueAtVia W (towerConstantsHom l b) z x := by
  cases x with
  | none =>
    show 1 < W.valuation z ↔ z ∉ W
    rw [← ValuationSubring.valuation_le_one_iff, not_le]
  | some c => rfl

theorem overPt_iff_hasValueAt {k1 : Type} [Field k1] (V : HPlace k1 (RatFunc k1)) (x : Option k1) :
    OverPt x V ↔ hasValueAtVia V.1 (algebraMap k1 (RatFunc k1)) RatFunc.X x := by
  cases x with
  | none => exact PointPlaceInjectivity.overPt_none_iff V
  | some c => rfl

variable {k k1 : Type} [Field k] [Field k1] [IsAlgClosed k]

def ratFuncToTower (l : ℕ) {n : ℕ} (b : Fin n → Option k) (th : k1 ≃+* k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z})) : RatFunc k1 →+* MarkedLineTower l b :=
  (IntermediateField.fixedField (lineCoverFixingSubgroup l b z)).val.toRingHom.comp
    (ratFuncEquivFixedField l b th z ht).toRingHom

variable (l : ℕ) {n : ℕ} (b : Fin n → Option k) (th : k1 ≃+* k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z}))

theorem ratFuncToTower_X : ratFuncToTower l b th z ht RatFunc.X = z := ratFuncEquivFixedField_X l b th z ht

theorem ratFuncToTower_C : (ratFuncToTower l b th z ht).comp (algebraMap k1 (RatFunc k1)) =
    (towerConstantsHom l b).comp th.toRingHom := by
  exact RingHom.ext fun c => ratFuncEquivFixedField_C l b th z ht c

theorem hasValueAtValuationRing_pull (W : ValuationSubring (MarkedLineTower l b)) (x : Option k1) :
    hasValueAtValuationRing l b z W (Option.map th x) ↔
      hasValueAtVia (W.comap (ratFuncToTower l b th z ht)) (algebraMap k1 (RatFunc k1)) RatFunc.X x := by
  have key := hasValueAtVia_map (ratFuncToTower l b th z ht) (P := W.comap (ratFuncToTower l b th z ht)) rfl
    (algebraMap k1 (RatFunc k1)) RatFunc.X x
  rw [ratFuncToTower_X, ratFuncToTower_C l b th z ht, hasValueAtVia_th] at key
  rw [hasValueAtValuationRing_iff]
  exact key

theorem hasValueAtValuationRing_over (W : ValuationSubring (MarkedLineTower l b)) (V : HPlace k1 (RatFunc k1))
    (hV : V.1 = W.comap (ratFuncToTower l b th z ht)) (x : Option k1) :
    OverPt x V ↔ hasValueAtValuationRing l b z W (Option.map th x) := by
  rw [hasValueAtValuationRing_pull l b th z ht, overPt_iff_hasValueAt, hV]

theorem comap_place_isPlace_of_value (W : ValuationSubring (MarkedLineTower l b)) (hW : ∀ c : k, cM l b c ∈ W) (x : Option k1)
    (hx : hasValueAtValuationRing l b z W (Option.map th x)) :
    (∀ c : k1, algebraMap k1 (RatFunc k1) c ∈ W.comap (ratFuncToTower l b th z ht)) ∧
      W.comap (ratFuncToTower l b th z ht) ≠ ⊤ := by
  have hC : ∀ c : k1, ratFuncToTower l b th z ht (algebraMap k1 (RatFunc k1) c) = cM l b (th c) := fun c =>
    RingHom.congr_fun (ratFuncToTower_C l b th z ht) c
  refine ⟨fun c => by rw [ValuationSubring.mem_comap, hC]; exact hW _, fun htop => ?_⟩
  rw [hasValueAtValuationRing_pull l b th z ht, htop] at hx
  cases x with
  | none => exact hx (ValuationSubring.mem_top _)
  | some c =>
    have h1 : (⊤ : ValuationSubring (RatFunc k1)).valuation (RatFunc.X - algebraMap k1 _ c) < 1 := hx
    have hne : (RatFunc.X - algebraMap k1 (RatFunc k1) c) ≠ 0 := by
      intro h0
      have hT : Transcendental k1 (RatFunc.X : RatFunc k1) := RatFunc.transcendental_X
      exact hT (sub_eq_zero.1 h0 ▸ isAlgebraic_algebraMap c)
    have hu : IsUnit (⟨_, ValuationSubring.mem_top (RatFunc.X - algebraMap k1 (RatFunc k1) c)⟩ :
        (⊤ : ValuationSubring (RatFunc k1))) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨_, ValuationSubring.mem_top
        (RatFunc.X - algebraMap k1 (RatFunc k1) c)⁻¹⟩, Subtype.ext ?_⟩
      exact mul_inv_cancel₀ hne
    have hu1 := (ValuationSubring.valuation_eq_one_iff _ _).1 hu
    exact absurd hu1 (ne_of_lt h1)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
