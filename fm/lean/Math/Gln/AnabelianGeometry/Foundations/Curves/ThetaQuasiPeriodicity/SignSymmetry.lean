import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DegreeOne

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace FrameSignBilinear

open PadicSections.B

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def sZ (Φ : C.Frm) (Y : C.Dv) (V : C.CurvePlace₂) : ℤ := Y.sum fun W n => if Φ.lt W V then n else 0

theorem sZ_add (Φ : C.Frm) (Y Y' : C.Dv) (V : C.CurvePlace₂) : sZ Φ (Y + Y') V = sZ Φ Y V + sZ Φ Y' V := by
  unfold sZ
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun W a b => by split_ifs <;> simp)

theorem sZ_sub (Φ : C.Frm) (Y Y' : C.Dv) (V : C.CurvePlace₂) : sZ Φ (Y - Y') V = sZ Φ Y V - sZ Φ Y' V := by
  have := sZ_add Φ (Y - Y') Y' V
  rw [sub_add_cancel] at this
  omega

theorem frameSign_eq_neg_one_zpow (Φ : C.Frm) (Y : C.Dv) (V : C.CurvePlace₂) : Cv.sg Φ Y V = (-1 : Ω) ^ sZ Φ Y V := by
  unfold Cv.sg sZ
  simp only [Finsupp.sum, Finset.sum_filter]

def βZ (Φ : C.Frm) (Df D : C.Dv) : ℤ := D.sum fun V n => n * sZ Φ Df V

theorem signExponentForm_add_right (Φ : C.Frm) (Df D D' : C.Dv) : βZ Φ Df (D + D') = βZ Φ Df D + βZ Φ Df D' := by
  unfold βZ
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun V a b => by ring)

theorem signExponentForm_add_left (Φ : C.Frm) (Df Df' D : C.Dv) : βZ Φ (Df + Df') D = βZ Φ Df D + βZ Φ Df' D := by
  unfold βZ
  simp_rw [sZ_add, mul_add]
  exact Finsupp.sum_add

theorem βZ_single (Φ : C.Frm) (Df : C.Dv) (V : C.CurvePlace₂) : βZ Φ Df (Finsupp.single V 1) = sZ Φ Df V := by
  unfold βZ
  rw [Finsupp.sum_single_index (by simp), one_mul]

def β (Φ : C.Frm) : C.Dv →+ C.Dv →+ ZMod 2 :=
  AddMonoidHom.mk' (fun Df => AddMonoidHom.mk' (fun D => ((βZ Φ Df D : ℤ) : ZMod 2))
    (fun D D' => by rw [signExponentForm_add_right]; push_cast; rfl))
    (fun Df Df' => by
      refine AddMonoidHom.ext fun D => ?_
      show ((βZ Φ (Df + Df') D : ℤ) : ZMod 2) = ((βZ Φ Df D : ℤ) : ZMod 2) + ((βZ Φ Df' D : ℤ) : ZMod 2)
      rw [signExponentForm_add_left]; push_cast; rfl)

theorem β_apply (Φ : C.Frm) (Df D : C.Dv) : β Φ Df D = ((βZ Φ Df D : ℤ) : ZMod 2) := rfl

theorem negpow_val (n : ℤ) : (-1 : Ω) ^ ((n : ZMod 2).val) = (-1 : Ω) ^ n := by
  have h1 : (((n : ZMod 2).val : ℕ) : ℤ) = n % 2 := ZMod.val_intCast n
  rw [← zpow_natCast, h1]
  have h2 : n = n % 2 + 2 * (n / 2) := by omega
  conv_rhs => rw [h2]
  rw [zpow_add₀ (by norm_num), zpow_mul]
  norm_num

theorem sum_deg (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {X : C.Dv} (hX : X ∈ B.DegreeZeroDivisors Ω C.F) :
    ∑ V ∈ X.support, X V = 0 := by
  have h : B.HDiv.deg X = 0 := AddMonoidHom.mem_ker.1 hX
  unfold B.HDiv.deg Finsupp.sum at h
  simp only [Cv.place_deg_eq_one_of_hasLaurentCoefficients hc Φ, Nat.cast_one, mul_one] at h
  exact h

theorem βZ_symm (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {X Y : C.Dv} (hX : X ∈ B.DegreeZeroDivisors Ω C.F)
    (hY : Y ∈ B.DegreeZeroDivisors Ω C.F) (hXY : Disjoint X.support Y.support) :
    βZ Φ Y X + βZ Φ X Y = 0 := by
  have := Φ.strictTotalOrder
  have e1 : βZ Φ Y X = ∑ V ∈ X.support, ∑ W ∈ Y.support, (if Φ.lt W V then X V * Y W else 0) := by
    unfold βZ sZ Finsupp.sum
    refine Finset.sum_congr rfl fun V _ => ?_
    show X V * ∑ W ∈ Y.support, (if Φ.lt W V then Y W else 0) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    split_ifs <;> simp
  have e2 : βZ Φ X Y = ∑ V ∈ X.support, ∑ W ∈ Y.support, (if Φ.lt V W then X V * Y W else 0) := by
    unfold βZ sZ Finsupp.sum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    show Y V * ∑ W ∈ X.support, (if Φ.lt W V then X W else 0) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [e1, e2, ← Finset.sum_add_distrib]
  have e3 : ∀ V ∈ X.support, (∑ W ∈ Y.support, (if Φ.lt W V then X V * Y W else 0)) +
      (∑ W ∈ Y.support, (if Φ.lt V W then X V * Y W else 0)) = X V * ∑ W ∈ Y.support, Y W := by
    intro V hV
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W hW => ?_
    have hne : W ≠ V := fun e => Finset.disjoint_left.1 hXY hV (e ▸ hW)
    rcases trichotomous_of Φ.lt W V with h | h | h
    · rw [if_pos h, if_neg (asymm h), add_zero]
    · exact absurd h hne
    · rw [if_neg (asymm h), if_pos h, zero_add]
  rw [Finset.sum_congr rfl e3, ← Finset.sum_mul, sum_deg hc Φ hX, zero_mul]

theorem β_symm (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {X Y : C.Dv} (hX : X ∈ B.DegreeZeroDivisors Ω C.F)
    (hY : Y ∈ B.DegreeZeroDivisors Ω C.F) (hXY : Disjoint X.support Y.support) : β Φ Y X = β Φ X Y := by
  rw [β_apply, β_apply]
  have h := βZ_symm hc Φ hX hY hXY
  have : βZ Φ Y X = -βZ Φ X Y := by omega
  rw [this, Int.cast_neg, ZMod.neg_eq_self_mod_two]

end FrameSignBilinear
end PadicSections.G.ThetaVarieties
