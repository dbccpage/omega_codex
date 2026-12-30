import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Invariant
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.ValueUnderMoebius
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.ValueUnderRoot

noncomputable section

namespace PadicSections
namespace G
namespace PlacesOverLinePoints

open B ChainInvariant MoebiusChainField GenusZeroSpecialisation HR PlaceValueInverse MoebiusPlaceValue PlaceValueOfRoot

variable {k : Type} [Field k]

theorem X_ne (c : k) : (RatFunc.X : RatFunc k) ≠ algebraMap k (RatFunc k) c := by
  intro h
  have := congrArg RatFunc.intDegree h
  rw [RatFunc.algebraMap_eq_C, RatFunc.intDegree_X, RatFunc.intDegree_C] at this
  exact one_ne_zero this

theorem ne_algebraMap_of_TC {y : AlgebraicClosure (RatFunc k)} (h : GeneratesRationalCoordinate y) (c : k) :
    y ≠ algebraMap k (AlgebraicClosure (RatFunc k)) c := by
  intro hy
  have hle : Subfield.closure (Set.range (algebraMap k (AlgebraicClosure (RatFunc k))) ∪ {y}) ≤
      (algebraMap k (AlgebraicClosure (RatFunc k))).fieldRange := by
    rw [Subfield.closure_le]
    rintro x (⟨c', rfl⟩ | hx)
    · exact ⟨c', rfl⟩
    · rw [Set.mem_singleton_iff] at hx; exact ⟨c, by rw [hx, hy]⟩
  obtain ⟨c', hc'⟩ := hle h
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))] at hc'
  exact X_ne c' ((algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))).injective hc').symm

variable {l n : ℕ} {a : Fin n → Option k}

theorem towerPlaceHasValue_iff_vF (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) (x : MarkedLineTower l a)
    (c : Option k) : TowerPlaceHasValue W x c ↔ vF W.1 x c := by
  cases c <;> rfl

theorem hkW (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) :
    ∀ c : k, algebraMap k (MarkedLineTower l a) c ∈ W.1 := by
  intro c
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) (MarkedLineTower l a)]
  exact W.2.2 c

theorem coe_algebraMap_Ma (c : k) : ((algebraMap k (MarkedLineTower l a) c : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) =
    algebraMap k (AlgebraicClosure (RatFunc k)) c := by
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) (MarkedLineTower l a),
    IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))]
  rfl

theorem overPtE (x : Option k) (V : HPlace k (RatFunc k)) : OverPt x V ↔ vF V.1 RatFunc.X x := by
  cases x <;> rfl

end PlacesOverLinePoints

open B ChainInvariant MoebiusChainField GenusZeroSpecialisation HR PlaceValueInverse MoebiusPlaceValue PlaceValueOfRoot PlacesOverLinePoints

theorem placesOverPointsByValue_holds : PlacesOverPointsByValue := by
  intro k _ l n a _ _ _ _ _ ht W
  have hf : ∀ c : k, algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) c) =
      algebraMap k (MarkedLineTower l a) c := fun c => (IsScalarTower.algebraMap_apply k (RatFunc k) (MarkedLineTower l a) c).symm
  have htX : (⟨_, ht⟩ : MarkedLineTower l a) = algebraMap (RatFunc k) (MarkedLineTower l a) RatFunc.X := rfl
  constructor
  · rintro ⟨i, V, hV, hc⟩
    refine ⟨a i, ⟨i, rfl⟩, ?_⟩
    rw [towerPlaceHasValue_iff_vF, htX, ← v_comap W.1 _ hf, hc]
    exact (overPtE _ _).1 hV
  · rintro ⟨c, ⟨i, rfl⟩, hv⟩
    rw [towerPlaceHasValue_iff_vF, htX, ← v_comap W.1 _ hf] at hv
    refine ⟨i, ⟨W.1.comap (algebraMap (RatFunc k) (MarkedLineTower l a)), fun c => W.2.2 c, ?_⟩, (overPtE _ _).2 hv, rfl⟩
    intro htop
    rw [htop] at hv
    cases h : a i with
    | none => rw [h] at hv; simp [vF, one_lt_iff] at hv
    | some c =>
      rw [h] at hv
      simp only [vF, lt_one_iff, ValuationSubring.mem_top, not_true_eq_false, or_false, sub_eq_zero] at hv
      exact X_ne c hv

theorem chainStepPlaces_holds : ChainStepPlaces := by
  intro k _ l n a hac hl _ _ _ y S hI al be _ _ hne z hzl hz W
  obtain ⟨hy, -, -, -, hTC, hPl⟩ := hI
  rw [hPl W]
  have hk := hkW W
  have hl0 : l ≠ 0 := hl.ne_zero
  have hnc : ∀ c : k, (⟨y, hy⟩ : MarkedLineTower l a) ≠ algebraMap k (MarkedLineTower l a) c := by
    intro c h
    exact ne_algebraMap_of_TC hTC c (by rw [← coe_algebraMap_Ma c, ← h])
  have hZ : (⟨z, hz⟩ : MarkedLineTower l a) ^ l = moebiusCoordField al be (⟨y, hy⟩ : MarkedLineTower l a) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    change z ^ l = _
    rw [hzl]
    cases al <;> cases be <;> simp [moebiusCoordField, moebiusCoordinate, coe_algebraMap_Ma]
  have vY := fun s => hasValue_moebius_iff W.1 hk hne hnc s
  constructor
  · rintro ⟨s, hs, hv⟩
    rw [towerPlaceHasValue_iff_vF] at hv
    have hv' := (vY s).2 hv
    cases hm : moebiusPoint al be s with
    | none =>
      rw [hm, ← hZ, r_none W.1 hl0] at hv'
      exact ⟨none, Or.inl ⟨rfl, s, hs, hm⟩, (towerPlaceHasValue_iff_vF _ _ _).2 hv'⟩
    | some d =>
      rw [hm, ← hZ] at hv'
      obtain ⟨c, hc, hvc⟩ := r_back W.1 hl0 _ d hv'
      exact ⟨some c, Or.inr ⟨c, rfl, s, hs, by rw [hm, hc]⟩, (towerPlaceHasValue_iff_vF _ _ _).2 hvc⟩
  · rintro ⟨c0, hc0, hv⟩
    rw [towerPlaceHasValue_iff_vF] at hv
    rcases hc0 with ⟨rfl, s, hs, hm⟩ | ⟨c, rfl, s, hs, hm⟩
    · refine ⟨s, hs, (towerPlaceHasValue_iff_vF _ _ _).2 ((vY s).1 ?_)⟩
      rw [hm, ← hZ]; exact (r_none W.1 hl0 _).2 hv
    · refine ⟨s, hs, (towerPlaceHasValue_iff_vF _ _ _).2 ((vY s).1 ?_)⟩
      rw [hm, ← hZ]; exact r_some W.1 hk l _ c hv

end G
end PadicSections
