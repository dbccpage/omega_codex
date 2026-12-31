import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.LineGroup.ProfiniteQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Main

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord ord_add_of_lt ord_const ord_add_ge in_exists_zero in_exists_pole in_X_trans in_value in_pole in_zero
  mem_iff_ord ord_inv valuation_lt_one_iff_inv_not_mem₃)
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem ge_uniq {V : Place (AA K Ω) (RatFunc (AA K Ω))} {a b : AA K Ω} (ha : 0 < ord V (xm a))
    (hb : 0 < ord V (xm b)) : a = b := by
  by_contra hne
  have hc : algebraMap (AA K Ω) (RatFunc (AA K Ω)) (b - a) ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (Ne.symm hne))
  have e : xm a = algebraMap (AA K Ω) (RatFunc (AA K Ω)) (b - a) + xm b := by
    simp only [xm, map_sub]; ring
  have h := (ord_add_of_lt V (g := xm b) hc (Or.inr (by rw [ord_const]; exact hb))).2
  rw [← e, ord_const] at h
  omega

theorem ord_X_nonneg_of_ord_pos {V : Place (AA K Ω) (RatFunc (AA K Ω))} {a : AA K Ω} (ha : 0 < ord V (xm a)) :
    0 ≤ ord V (RatFunc.X : RatFunc (AA K Ω)) := by
  have e : (RatFunc.X : RatFunc (AA K Ω)) = xm a + algebraMap (AA K Ω) (RatFunc (AA K Ω)) a := by
    simp only [xm]; ring
  have h := ord_add_ge V (n := 0) (f := xm a) (g := algebraMap (AA K Ω) (RatFunc (AA K Ω)) a)
    (Or.inr ha.le) (Or.inr (by rw [ord_const]))
  rw [← e] at h
  rcases h with h | h
  · exact absurd h RatFunc.X_ne_zero
  · exact h

open Classical
variable (K Ω)
def gePt (a : AA K Ω) : Place (AA K Ω) (RatFunc (AA K Ω)) := (in_exists_zero a).choose
theorem ge_Pt (a : AA K Ω) : 0 < ord (gePt K Ω a) (xm a) := (in_exists_zero a).choose_spec
def gePi : Place (AA K Ω) (RatFunc (AA K Ω)) := (in_exists_pole (k := AA K Ω) in_X_trans RatFunc.adjoin_X).choose
theorem ge_Pi : ord (gePi K Ω) (RatFunc.X : RatFunc (AA K Ω)) < 0 :=
  (in_exists_pole (k := AA K Ω) in_X_trans RatFunc.adjoin_X).choose_spec
def geS {n : ℕ} (y : Fin n → K) : Finset (Place (AA K Ω) (RatFunc (AA K Ω))) :=
  insert (gePi K Ω) (Finset.univ.image fun c : Fin n => gePt K Ω (algebraMap K (AA K Ω) (y c)))
variable {K Ω}

theorem ge_S_card {n : ℕ} (y : Fin n → K) : (geS K Ω y).card ≤ n + 1 := by
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
    (f := fun c : Fin n => gePt K Ω (algebraMap K (AA K Ω) (y c)))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem ge_S_ne {n : ℕ} (y : Fin n → K) : (geS K Ω y).Nonempty := Finset.insert_nonempty _ _

end
end AbsoluteGrothendieck.GenusZeroProLGluing
