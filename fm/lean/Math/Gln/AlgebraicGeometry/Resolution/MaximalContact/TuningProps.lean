import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.SheafOrderDrop
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningBalanced
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningChart

universe u

open AlgebraicGeometry CategoryTheory

namespace Hironaka

private theorem dvd_foldr_lcm : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ∣ l.foldr Nat.lcm 1
  | [], w, h => absurd h (by simp)
  | (a :: l), w, h => by
      show w ∣ Nat.lcm a (l.foldr Nat.lcm 1)
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact Nat.dvd_lcm_left _ _
      · exact dvd_trans (dvd_foldr_lcm l w h) (Nat.dvd_lcm_right _ _)

theorem dvd_lcmUpTo (m w : ℕ) (hw : 1 ≤ w) (hwm : w ≤ m) : w ∣ lcmUpTo m :=
  dvd_foldr_lcm _ w (List.mem_range'_1.mpr ⟨hw, by omega⟩)

private theorem foldr_lcm_range'_pos :
    ∀ (n s : ℕ), 0 < s → 0 < (List.range' s n).foldr Nat.lcm 1
  | 0, s, _ => Nat.one_pos
  | (n + 1), s, hs => by
      have h := foldr_lcm_range'_pos n (s + 1) (by omega)
      show 0 < Nat.lcm s ((List.range' (s + 1) n).foldr Nat.lcm 1)
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem lcmUpTo_pos (m : ℕ) : 0 < lcmUpTo m :=
  foldr_lcm_range'_pos m 1 Nat.one_pos

private theorem enat_le_of_not_succ_le {a : ℕ∞} {s : ℕ}
    (h : ¬ (((s + 1 : ℕ)) : ℕ∞) ≤ a) : a ≤ (s : ℕ∞) := by
  rcases eq_or_ne a ⊤ with rfl | hne
  · exact absurd le_top h
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hne
    have hn : ¬ (s + 1 ≤ n) := fun hh => h (by exact_mod_cast hh)
    have hns : n ≤ s := by omega
    exact_mod_cast hns

theorem tunedSheaf_mul_eq : TunedSheafMulEqStatement.{u} := by
  intro k hk hchar hnoeth X p hsmooth hft I m hm hmax r t ht
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, tunedSheaf_ideal, tunedSheaf_ideal,
    tunedSheaf_ideal]
  exact @tunedIdeal_mul_balanced k _ _ _ (sectionsAlgebra k p U.1) (I.ideal U) m (lcmUpTo m)
    (lcmUpTo_pos m) (fun w hw1 hw2 => dvd_lcmUpTo m w hw1 hw2) r t ht

theorem tunedSheaf_pow : TunedSheafPowStatement.{u} := by
  intro k hk hchar hnoeth X p hsmooth hft I m hm hmax r hr j hj
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, tunedSheaf_ideal, tunedSheaf_ideal]
  exact @tunedIdeal_pow_balanced k _ _ _ (sectionsAlgebra k p U.1) (I.ideal U) m (lcmUpTo m)
    (lcmUpTo_pos m) (fun w hw1 hw2 => dvd_lcmUpTo m w hw1 hw2) r hr j hj

theorem derivIdealSheafIter_tunedSheaf_pow_le : DerivIterTunedSheafPowLeStatement.{u} := by
  intro k hk hchar hnoeth X p hsmooth hft I m hm hmax r hr i hi
  refine Scheme.IdealSheafData.le_def.mpr ?_
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Pi.pow_apply, derivIdealSheafIter_ideal, tunedSheaf_ideal]
  exact @derivIdealIter_tunedIdeal_pow_le k _ _ _ (sectionsAlgebra k p U.1) (I.ideal U) m
    (lcmUpTo m) (lcmUpTo_pos m) (fun w hw1 hw2 => dvd_lcmUpTo m w hw1 hw2) r hr i hi

theorem coSupport_tunedSheaf_eq_and_orderLE : TunedSheafOrderStatement.{u} := by
  intro k hk hchar hnoeth X p hsmooth hft I m hm hmax s hs
  have hC := derivIdealSheafIter_pred_tunedSheaf k X p I m hm hmax s hs
  refine ⟨?_, ?_⟩
  · have hA := support_derivIdealSheafIter_eq_coSupport k p (tunedSheaf k p I m s) hs
    have hB := support_derivIdealSheafIter_eq_coSupport k p I hm
    rw [← hA, hC]
    exact hB
  · intro x
    have hordI : orderAt I x ≤ (m : ℕ∞) := hmax.orderLE x
    have hx2 : x ∉ coSupport I (m + 1) := by
      rw [mem_coSupport_iff]
      intro hcon
      have hle := le_trans hcon hordI
      have hmm : m + 1 ≤ m := by exact_mod_cast hle
      omega
    have hcs : coSupport (derivIdealSheafIter k p (m - 1) I) ((m + 1) - (m - 1))
        = coSupport I (m + 1) := coSupport_derivIdealSheafIter k p I (by omega)
    have ha : ¬ (((2 : ℕ) : ℕ∞) ≤ orderAt (derivIdealSheafIter k p (m - 1) I) x) := by
      rw [← mem_coSupport_iff]
      have h2 : (2 : ℕ) = (m + 1) - (m - 1) := by omega
      rw [h2, hcs]
      exact hx2
    refine enat_le_of_not_succ_le ?_
    intro hcon
    have he : 2 + (s - 1) = s + 1 := by omega
    have h1 : (((2 + (s - 1) : ℕ)) : ℕ∞) ≤ orderAt (tunedSheaf k p I m s) x := by
      rw [he]
      exact hcon
    have h2 := le_orderAt_derivIdealSheafIter k p (tunedSheaf k p I m s) x 2 (s - 1) h1
    rw [hC] at h2
    exact ha h2

end Hironaka
