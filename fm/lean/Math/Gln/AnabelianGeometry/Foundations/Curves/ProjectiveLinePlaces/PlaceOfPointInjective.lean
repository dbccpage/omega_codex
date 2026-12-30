import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroFamily

noncomputable section

namespace PadicSections
namespace G
namespace PointPlaceInjectivity

open HR ProjectiveLineFamily B

variable {k' : Type} [Field k']

theorem const_mem (V : HPlace k' (RatFunc k')) (c : k') : algebraMap k' (RatFunc k') c ∈ V.1 := V.2.1 c

theorem val_const (V : HPlace k' (RatFunc k')) {c : k'} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k' (RatFunc k') c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.1.valuation (algebraMap k' (RatFunc k') c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; simpa using hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem X_sub_ne (c : k') : (RatFunc.X - algebraMap k' (RatFunc k') c) ≠ 0 := by
  intro h
  have := congrArg RatFunc.intDegree (sub_eq_zero.1 h)
  rw [RatFunc.intDegree_X, show algebraMap k' (RatFunc k') c = RatFunc.C c from rfl,
    RatFunc.intDegree_C] at this
  simp at this

theorem overPt_some_iff (V : HPlace k' (RatFunc k')) (c : k') :
    OverPt (some c) V ↔ (RatFunc.X - algebraMap k' (RatFunc k') c)⁻¹ ∉ V.1 := by
  show V.1.valuation _ < 1 ↔ _
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') c) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (X_sub_ne c))
  exact (one_lt_inv₀ h0).symm

theorem overPt_none_iff (V : HPlace k' (RatFunc k')) :
    OverPt (none : Option k') V ↔ (RatFunc.X : RatFunc k') ∉ V.1 := by
  show 1 < V.1.valuation _ ↔ _
  rw [← ValuationSubring.valuation_le_one_iff, not_le]

theorem overPt_unique {V : HPlace k' (RatFunc k')} {x y : Option k'} (hx : OverPt x V)
    (hy : OverPt y V) : x = y := by
  rcases x with _ | c <;> rcases y with _ | d
  · rfl
  · exfalso
    have h1 : (RatFunc.X : RatFunc k') ∉ V.1 := (overPt_none_iff V).1 hx
    have h2 : V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') d) < 1 := hy
    apply h1
    have : (RatFunc.X : RatFunc k') = (RatFunc.X - algebraMap k' (RatFunc k') d) + algebraMap k' _ d := by ring
    rw [this]
    exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 h2.le) (V.2.1 d)
  · exfalso
    have h1 : (RatFunc.X : RatFunc k') ∉ V.1 := (overPt_none_iff V).1 hy
    have h2 : V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') c) < 1 := hx
    apply h1
    have : (RatFunc.X : RatFunc k') = (RatFunc.X - algebraMap k' (RatFunc k') c) + algebraMap k' _ c := by ring
    rw [this]
    exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 h2.le) (V.2.1 c)
  · by_contra hne
    have hcd : d - c ≠ 0 := fun h => hne (by rw [sub_eq_zero.1 h])
    have h1 : V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') c) < 1 := hx
    have h2 : V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') d) < 1 := hy
    have e : algebraMap k' (RatFunc k') (d - c) =
        (RatFunc.X - algebraMap k' (RatFunc k') c) - (RatFunc.X - algebraMap k' (RatFunc k') d) := by
      rw [map_sub]; ring
    have h3 : V.1.valuation (algebraMap k' (RatFunc k') (d - c)) < 1 := by
      rw [e]
      exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h1 h2)
    rw [val_const V hcd] at h3
    exact lt_irrefl _ h3

theorem placeOverPoint_congr {x y : Option k'} (h : x = y) (hx : ∃ V : HPlace k' (RatFunc k'), OverPt x V)
    (hy : ∃ V : HPlace k' (RatFunc k'), OverPt y V) : placeOverPoint x hx = placeOverPoint y hy := by
  subst h; rfl

theorem placeOverPoint_over (x : Option k') (hx : ∃ V : HPlace k' (RatFunc k'), OverPt x V) :
    OverPt x (placeOverPoint x hx) := hx.choose_spec

theorem eq_placeOverPoint {n : ℕ} {a : Fin n → Option k'} (hP : ∀ c, ∃ V : HPlace k' (RatFunc k'), OverPt (a c) V)
    (hS : Set.range (fun c => placeOverPoint (a c) (hP c)) = ptS a) {V : HPlace k' (RatFunc k')} {i : Fin n}
    (hV : OverPt (a i) V) : V = placeOverPoint (a i) (hP i) := by
  have hmem : V ∈ ptS a := ⟨i, hV⟩
  rw [← hS] at hmem
  obtain ⟨j, rfl⟩ := hmem
  exact placeOverPoint_congr (overPt_unique (placeOverPoint_over _ _) hV) _ _

theorem placeOverPoint_inj {n : ℕ} {a : Fin n → Option k'} (ha : Function.Injective a)
    (hP : ∀ c, ∃ V : HPlace k' (RatFunc k'), OverPt (a c) V) :
    Function.Injective (fun c => placeOverPoint (a c) (hP c)) := by
  intro i j h
  apply ha
  have h1 := placeOverPoint_over (a i) (hP i)
  have h2 := placeOverPoint_over (a j) (hP j)
  simp only at h
  rw [h] at h1
  exact overPt_unique h1 h2

end PointPlaceInjectivity
end G
end PadicSections
