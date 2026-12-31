import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesFactorization.ShiftedSeries
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.ClassOfProduct
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section K3a
variable {r : ℕ} {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr r S K)

theorem coeff_pt_eq_zero_of_eq (j j' : Fin (r + 1)) (z : S) (h : j' = j) : ∀ i < -((1 : ℕ) : ℤ), L.co (L.pt j z) j' i = 0 := by
  intro i hi; subst h
  rw [coeff_pt_eq, if_neg (by omega), Pi.single_eq_same, Pi.single_eq_of_ne (by omega), sub_zero]

theorem coeff_pt_eq_zero_of_ne (j j' : Fin (r + 1)) (z : S) (h : j' ≠ j) : ∀ i < -((0 : ℕ) : ℤ), L.co (L.pt j z) j' i = 0 := by
  intro i hi
  rw [coeff_pt_eq, if_neg (by omega), Pi.single_eq_of_ne h, Pi.zero_apply, sub_zero]

theorem shiftedDiscSeries_pt_self (j : Fin (r + 1)) (z : S) :
    ShiftedDiscSeries L (L.pt j z) j 1 = PowerSeries.X - PowerSeries.C z := by
  ext n
  rcases n with _ | _ | n <;>
    simp [ShiftedDiscSeries, coeff_pt_eq, PowerSeries.coeff_X, PowerSeries.coeff_C, Pi.single_apply] <;> omega

theorem shiftedDiscSeries_pt_of_ne (j j' : Fin (r + 1)) (z : S) (h : j' ≠ j) : ShiftedDiscSeries L (L.pt j z) j' 0 = 1 := by
  ext n
  simp only [ShiftedDiscSeries, PowerSeries.coeff_mk, coeff_pt_eq, Pi.single_eq_of_ne h, Pi.zero_apply, sub_zero,
    PowerSeries.coeff_one]
  rcases n with _ | n <;> simp <;> omega

theorem shiftedDiscSeries_prod_pt (j : Fin (r + 1)) (W : Multiset (Fin (r + 1) × S)) :
    (∀ i < -(Multiset.card (W.filter fun q => q.1 = j) : ℤ), L.co (W.map fun q => L.pt q.1 q.2).prod j i = 0) ∧
    ShiftedDiscSeries L (W.map fun q => L.pt q.1 q.2).prod j (Multiset.card (W.filter fun q => q.1 = j)) =
      ((W.filter fun q => q.1 = j).map fun q => PowerSeries.X - PowerSeries.C q.2).prod := by
  induction W using Multiset.induction_on with
  | empty =>
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [Multiset.map_zero, Multiset.prod_zero]
      rw [laurent_coeff_one₃, if_neg (by simp at hi; omega)]
    · simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.filter_zero, Multiset.card_zero]
      exact shiftedDiscSeries_one L j
  | cons q W ih =>
    obtain ⟨ih1, ih2⟩ := ih
    by_cases hq : q.1 = j
    · rw [Multiset.filter_cons_of_pos (p := fun q : Fin (r + 1) × S => q.1 = j) W hq, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.map_cons,
        Multiset.prod_cons]
      have hz := coeff_pt_eq_zero_of_eq L q.1 j q.2 hq.symm
      refine ⟨fun i hi => ?_, ?_⟩
      · refine coeff_mul_eq_zero_of_lt L _ _ j 1 _ hz ih1 i ?_
        push_cast at hi ⊢; omega
      · rw [show Multiset.card (W.filter fun q => q.1 = j) + 1 = 1 + Multiset.card (W.filter fun q => q.1 = j) by ring,
          shiftedDiscSeries_mul L _ _ j 1 _ hz ih1, ih2, ← hq, shiftedDiscSeries_pt_self]
    · rw [Multiset.filter_cons_of_neg (p := fun q : Fin (r + 1) × S => q.1 = j) W hq, Multiset.map_cons, Multiset.prod_cons]
      have hz := coeff_pt_eq_zero_of_ne L q.1 j q.2 (Ne.symm hq)
      refine ⟨fun i hi => ?_, ?_⟩
      · refine coeff_mul_eq_zero_of_lt L _ _ j 0 _ hz ih1 i ?_
        push_cast at hi ⊢; omega
      · rw [show Multiset.card (W.filter fun q => q.1 = j) = 0 + Multiset.card (W.filter fun q => q.1 = j) by ring,
          shiftedDiscSeries_mul L _ _ j 0 _ hz ih1, ih2,
          shiftedDiscSeries_pt_of_ne L q.1 j q.2 (Ne.symm hq), one_mul]
end K3a
end PadicSections.G.LocalCurveModels
