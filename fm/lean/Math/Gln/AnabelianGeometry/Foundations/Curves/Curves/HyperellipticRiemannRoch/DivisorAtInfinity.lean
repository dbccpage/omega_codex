import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.DimensionDrop
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.PolesAtInfinity

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticInfinityDivisor

open RiemannRochSubspace₂ HyperellipticPlacesAtInfinity Classical

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem sum_multiplicity_nthRoots_le_two (c : K) : ∑ w ∈ (nthRoots 2 c).toFinset, ee w ≤ 2 := by
  by_cases hc : c = 0
  · have hsub : (nthRoots 2 c).toFinset ⊆ {0} := by
      intro w hw
      rw [Multiset.mem_toFinset, mem_nthRoots two_pos, hc] at hw
      rw [Finset.mem_singleton]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 hw
    calc ∑ w ∈ (nthRoots 2 c).toFinset, ee w ≤ ∑ w ∈ ({0} : Finset K), ee w :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 := by simp [ee]
  · have h1 : ∀ w ∈ (nthRoots 2 c).toFinset, ee w = 1 := by
      intro w hw
      rw [Multiset.mem_toFinset, mem_nthRoots two_pos] at hw
      have hw0 : w ≠ 0 := by
        rintro rfl
        apply hc
        rw [← hw]
        ring
      simp [ee, hw0]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots 2 c)

variable {f : K[X]}

def InfinityDivisorTerm (C : KCurve K F f) (g m : ℕ) (w : K) : PadicSections.B.HDiv K F :=
  if h : ∃ V, C.IsSecondChartPoint g V 0 w then Finsupp.single h.choose ((m * ee w : ℕ) : ℤ) else 0

def DivisorAtInfinity (C : KCurve K F f) (g m : ℕ) : PadicSections.B.HDiv K F :=
  ∑ w ∈ (nthRoots 2 (f.coeff (2 * g + 2))).toFinset, InfinityDivisorTerm C g m w

theorem infinityDivisorTerm_nonneg (C : KCurve K F f) (g m : ℕ) (w : K) (V : PadicSections.B.HPlace K F) :
    0 ≤ InfinityDivisorTerm C g m w V := by
  unfold InfinityDivisorTerm
  split_ifs with h
  · rw [Finsupp.single_apply]
    split_ifs <;> omega
  · simp

theorem divisorAtInfinity_nonneg (C : KCurve K F f) (g m : ℕ) (V : PadicSections.B.HPlace K F) : 0 ≤ DivisorAtInfinity C g m V := by
  unfold DivisorAtInfinity
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun w _ => infinityDivisorTerm_nonneg C g m w V

theorem mul_le_divisorAtInfinity (hOn : PlacePointOnCurve.{u}) (hUniq : CurvePointPlaceUnique.{u}) [IsAlgClosed K] {g : ℕ}
    (C : KCurve K F f) (hs : KSmooth f g) (m : ℕ) (V : PadicSections.B.HPlace K F) {w : K}
    (h : C.IsSecondChartPoint g V 0 w) : ((m * ee w : ℕ) : ℤ) ≤ DivisorAtInfinity C g m V := by
  have hw : w ∈ (nthRoots 2 (f.coeff (2 * g + 2))).toFinset :=
    Multiset.mem_toFinset.2 ((mem_nthRoots two_pos).2 ((hOn K F f g C hs V).2 w h))
  have hex : ∃ V, C.IsSecondChartPoint g V 0 w := ⟨V, h⟩
  have hV : hex.choose = V := (hUniq K F f g C hs hex.choose V).2 w hex.choose_spec h
  have e : InfinityDivisorTerm C g m w V = ((m * ee w : ℕ) : ℤ) := by
    unfold InfinityDivisorTerm
    rw [dif_pos hex, hV, Finsupp.single_eq_same]
  unfold DivisorAtInfinity
  rw [Finsupp.finsetSum_apply, ← e]
  exact Finset.single_le_sum (f := fun w => InfinityDivisorTerm C g m w V)
    (fun w _ => infinityDivisorTerm_nonneg C g m w V) hw

theorem infinityDivisorTerm_deg (hdeg : ∀ V : PadicSections.B.HPlace K F, V.deg = 1) (C : KCurve K F f) (g m : ℕ) (w : K) :
    PadicSections.B.HDiv.deg (InfinityDivisorTerm C g m w) ≤ ((m * ee w : ℕ) : ℤ) := by
  unfold InfinityDivisorTerm
  split_ifs with h
  · rw [RiemannRochDimensionChain.deg_single _ (hdeg _)]
  · have : PadicSections.B.HDiv.deg (0 : PadicSections.B.HDiv K F) = 0 := (PadicSections.B.degHom K F).map_zero
    rw [this]; omega

theorem deg_divisorAtInfinity_le (hdeg : ∀ V : PadicSections.B.HPlace K F, V.deg = 1) (C : KCurve K F f) (g m : ℕ) :
    PadicSections.B.HDiv.deg (DivisorAtInfinity C g m) ≤ 2 * m := by
  unfold DivisorAtInfinity
  have e : PadicSections.B.HDiv.deg (∑ w ∈ (nthRoots 2 (f.coeff (2 * g + 2))).toFinset, InfinityDivisorTerm C g m w) =
      ∑ w ∈ (nthRoots 2 (f.coeff (2 * g + 2))).toFinset, PadicSections.B.HDiv.deg (InfinityDivisorTerm C g m w) :=
    map_sum (PadicSections.B.degHom K F) _ _
  rw [e]
  have h2 := sum_multiplicity_nthRoots_le_two (f.coeff (2 * g + 2))
  calc ∑ w ∈ (nthRoots 2 (f.coeff (2 * g + 2))).toFinset, PadicSections.B.HDiv.deg (InfinityDivisorTerm C g m w)
      ≤ ∑ w ∈ (nthRoots 2 (f.coeff (2 * g + 2))).toFinset, ((m * ee w : ℕ) : ℤ) :=
        Finset.sum_le_sum fun w _ => infinityDivisorTerm_deg hdeg C g m w
    _ = ((m * ∑ w ∈ (nthRoots 2 (f.coeff (2 * g + 2))).toFinset, ee w : ℕ) : ℤ) := by
        rw [Finset.mul_sum]; push_cast; rfl
    _ ≤ 2 * m := by
        have : m * ∑ w ∈ (nthRoots 2 (f.coeff (2 * g + 2))).toFinset, ee w ≤ m * 2 :=
          Nat.mul_le_mul_left m h2
        omega

theorem ord_inv_le_neg_of_valuation_le (V : PadicSections.B.HPlace K F) {t : F} (ht : PadicSections.B.IsUnif V t) {z : F} (hz : z ≠ 0)
    {DQ : PadicSections.B.HDiv K F} (hDQ : PadicSections.B.IsDivOf K F z⁻¹ DQ) {k : ℤ}
    (hk : V.1.valuation z ≤ V.1.valuation t ^ k) : DQ V ≤ -k := by
  have h1 := hDQ V t ht
  have ht0 : 0 < V.1.valuation t := unif_val_pos V ht
  have hz0 : 0 < V.1.valuation z := zero_lt_iff.2 (by rw [Ne, Valuation.zero_iff]; exact hz)
  have h2 : V.1.valuation t ^ (-k) ≤ V.1.valuation t ^ (DQ V) := by
    rw [← h1, map_inv₀, zpow_neg]
    exact (inv_le_inv₀ (zpow_pos ht0 k) hz0).2 hk
  exact (zpow_le_zpow_iff_right_of_lt_one₀ ht0 ht.1).1 h2

theorem deg_nonneg (D : PadicSections.B.HDiv K F) (hD : ∀ W, 0 ≤ D W) : 0 ≤ PadicSections.B.HDiv.deg D := by
  unfold PadicSections.B.HDiv.deg Finsupp.sum
  exact Finset.sum_nonneg fun W _ => mul_nonneg (hD W) (Nat.cast_nonneg _)

end HyperellipticInfinityDivisor
end K
end PadicSections

end
