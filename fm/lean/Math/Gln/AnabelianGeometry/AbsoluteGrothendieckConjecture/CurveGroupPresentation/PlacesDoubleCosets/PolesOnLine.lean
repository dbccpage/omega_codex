import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaGeneratedAtPoints

namespace AbsoluteGrothendieck.CurveGroupType.PlacesDoubleCosets
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] {m : ℕ}

def singlePoleFunction (y : Fin m → k) : Fin (m + 1) → RatFunc k :=
  Fin.snoc (α := fun _ : Fin (m + 1) => RatFunc k)
    (fun c : Fin m => (RatFunc.X - algebraMap k (RatFunc k) (y c))⁻¹) RatFunc.X

theorem singlePoleFunction_castSucc (y : Fin m → k) (c : Fin m) :
    singlePoleFunction y c.castSucc = (RatFunc.X - algebraMap k (RatFunc k) (y c))⁻¹ := by simp [singlePoleFunction]

theorem singlePoleFunction_last (y : Fin m → k) : singlePoleFunction y (Fin.last m) = RatFunc.X := by simp [singlePoleFunction]

theorem ratFunc_X_sub_algebraMap_ne_zero (a : k) : (RatFunc.X : RatFunc k) - algebraMap k (RatFunc k) a ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_X, RatFunc.algebraMap_eq_C, RatFunc.intDegree_C] at this
  exact one_ne_zero this

theorem index_eq_of_singlePoleFunction_not_mem {y : Fin m → k} (hy : Function.Injective y) (V : ValuationSubring (RatFunc k))
    (hk : ∀ a : k, algebraMap k (RatFunc k) a ∈ V) {c c' : Fin (m + 1)} (h : singlePoleFunction y c ∉ V) (h' : singlePoleFunction y c' ∉ V) :
    c = c' := by
  have key : ∀ a : k, (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ∉ V → RatFunc.X ∈ V := fun a ha => by
    have := add_mem ((V.mem_or_inv_mem _).resolve_right ha) (hk a)
    rwa [sub_add_cancel] at this
  induction c using Fin.lastCases with
  | last =>
    induction c' using Fin.lastCases with
    | last => rfl
    | cast c' => exact absurd (key _ (singlePoleFunction_castSucc y c' ▸ h')) (singlePoleFunction_last y ▸ h)
  | cast c =>
    induction c' using Fin.lastCases with
    | last => exact absurd (key _ (singlePoleFunction_castSucc y c ▸ h)) (singlePoleFunction_last y ▸ h')
    | cast c' =>
      rw [singlePoleFunction_castSucc, ← valuation_lt_one_iff_inv_not_mem₃ V (ratFunc_X_sub_algebraMap_ne_zero _)] at h h'
      by_contra hne
      have h0 : y c - y c' ≠ 0 := sub_ne_zero.2 fun e => hne (by rw [hy e])
      have h1 := Valuation.map_sub_lt _ h' h
      rw [sub_sub_sub_cancel_left, ← map_sub, valuation_lt_one_iff_inv_not_mem₃ V ((map_ne_zero _).2 h0), ← map_inv₀] at h1
      exact h1 (hk _)

variable [CharZero k] [IsAlgClosed k]

theorem place_eq_of_singlePoleFunction_not_mem (y : Fin m → k) (c : Fin (m + 1)) (V W : Place k (RatFunc k))
    (h : singlePoleFunction y c ∉ V.1) (h' : singlePoleFunction y c ∉ W.1) : V = W := by
  rw [mem_iff_ord, not_le] at h h'
  by_contra hne
  induction c using Fin.lastCases with
  | last =>
    rw [singlePoleFunction_last] at h h'
    exact absurd h' (not_lt.2 ((in_pole h).2 W (Ne.symm hne)))
  | cast c =>
    rw [singlePoleFunction_castSucc, ord_inv] at h h'
    exact absurd (neg_lt_zero.1 h') (not_lt.2 ((in_zero (neg_lt_zero.1 h)).2 W (Ne.symm hne)))

omit [IsAlgClosed k] in
theorem liesOver_iff_singlePoleFunction_not_mem {M : Type} [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M] (y : Fin m → k) (V : Place k M) :
    (LiesOverInfty V ∨ ∃ c : Fin m, LiesOver V (Polynomial.X - Polynomial.C (y c))) ↔
      ∃ c : Fin (m + 1), algebraMap (RatFunc k) M (singlePoleFunction y c) ∉ V.1 := by
  rw [Fin.exists_fin_succ', or_comm, singlePoleFunction_last]
  refine or_congr (exists_congr fun c => ?_) ?_
  · rw [singlePoleFunction_castSucc, map_inv₀, ← valuation_lt_one_iff_inv_not_mem₃ V.1 ((map_ne_zero _).2 (ratFunc_X_sub_algebraMap_ne_zero _)), LiesOver, map_sub (algebraMap _ (RatFunc k)),
      RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  · rw [LiesOverInfty, ← V.1.valuation_le_one_iff, not_le]

end
end AbsoluteGrothendieck.CurveGroupType.PlacesDoubleCosets
