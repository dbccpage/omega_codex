import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.ValueAtPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate

noncomputable section

namespace PadicSections
namespace G
namespace MoebiusPlaceValue

open PlaceValueInverse MoebiusChainField

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def moebiusCoordField (al be : Option k) (y : F) : F :=
  match al, be with
  | some a, some b => (y - algebraMap k F a) / (y - algebraMap k F b)
  | some a, none => y - algebraMap k F a
  | none, some b => 1 / (y - algebraMap k F b)
  | none, none => y

theorem pt2 (b : k) (s : Option k) : moebiusPoint none (some b) s = projectiveLineInv (trP b s) := by
  cases s with
  | none => rfl
  | some c =>
    by_cases h : c = b
    · subst h; simp [moebiusPoint, projectiveLineInv, trP]
    · have h' : c - b ≠ 0 := sub_ne_zero.2 h
      simp [moebiusPoint, projectiveLineInv, trP, h, h']

theorem pt3 {a b : k} (hab : a ≠ b) (s : Option k) :
    moebiusPoint (some a) (some b) s = trP (-1) (scP (b - a) (projectiveLineInv (trP b s))) := by
  cases s with
  | none => simp [moebiusPoint, projectiveLineInv, trP, scP]
  | some c =>
    by_cases h : c = b
    · subst h; simp [moebiusPoint, projectiveLineInv, trP, scP]
    · have h' : c - b ≠ 0 := sub_ne_zero.2 h
      simp only [moebiusPoint, projectiveLineInv, trP, scP, h, h', if_false, Option.some.injEq]
      field_simp
      ring

theorem hasValue_moebius_iff (V : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ V) {al be : Option k}
    (hne : al ≠ be) {x : F} (hx : ∀ c : k, x ≠ algebraMap k F c) (s : Option k) :
    vF V (moebiusCoordField al be x) (moebiusPoint al be s) ↔ vF V x s := by
  have hxb : ∀ b : k, x - algebraMap k F b ≠ 0 := fun b => sub_ne_zero.2 (hx b)
  match al, be with
  | none, none => exact absurd rfl hne
  | some a, none =>
    have : moebiusPoint (some a) none s = trP a s := by cases s <;> rfl
    rw [this]; exact v_tr V hk a x s
  | none, some b =>
    rw [pt2, show moebiusCoordField none (some b) x = (x - algebraMap k F b)⁻¹ from one_div _]
    exact (v_inv V hk (hxb b) _).trans (v_tr V hk b x s)
  | some a, some b =>
    have hab : a ≠ b := fun h => hne (by rw [h])
    have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have e : moebiusCoordField (some a) (some b) x =
        algebraMap k F (b - a) * (x - algebraMap k F b)⁻¹ - algebraMap k F (-1) := by
      simp only [moebiusCoordField, map_sub, map_neg, map_one]
      field_simp [hxb b]
      ring
    rw [pt3 hab, e, v_tr V hk, v_sc V hk hba, v_inv V hk (hxb b), v_tr V hk]

end MoebiusPlaceValue
end G
end PadicSections
