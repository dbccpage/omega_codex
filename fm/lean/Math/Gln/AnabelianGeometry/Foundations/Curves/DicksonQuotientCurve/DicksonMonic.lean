import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem map_dicksonPolyRec {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    ∀ n, (DicksonPolyRec a n).map φ = DicksonPolyRec (φ a) n
  | 0 => by simp [DicksonPolyRec]
  | 1 => by simp [DicksonPolyRec]
  | (n + 2) => by
    rw [DicksonPolyRec, DicksonPolyRec, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      map_dicksonPolyRec φ a (n + 1), map_dicksonPolyRec φ a n, Polynomial.map_X, Polynomial.map_C]

theorem dicksonPolyRec_monic_natDegree {R : Type} [CommRing R] [Nontrivial R] (a : R) :
    ∀ n, 1 ≤ n → (DicksonPolyRec a n).Monic ∧ (DicksonPolyRec a n).natDegree = n
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simp [DicksonPolyRec]
  | (n + 2), _ => by
    obtain ⟨hm, hd⟩ := dicksonPolyRec_monic_natDegree a (n + 1) (by omega)
    have hXm : (X * DicksonPolyRec a (n + 1)).Monic := monic_X.mul hm
    have hXd : (X * DicksonPolyRec a (n + 1)).natDegree = n + 2 := by
      rw [monic_X.natDegree_mul hm, natDegree_X, hd]; omega
    have hle : (DicksonPolyRec a n).natDegree ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp [DicksonPolyRec]
      · exact (dicksonPolyRec_monic_natDegree a n h0).2.le
    have hlt : (C a * DicksonPolyRec a n).natDegree < (X * DicksonPolyRec a (n + 1)).natDegree := by
      rw [hXd]; exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
    have hdeg : (C a * DicksonPolyRec a n).degree < (X * DicksonPolyRec a (n + 1)).degree :=
      degree_lt_degree hlt
    refine ⟨?_, ?_⟩
    · rw [DicksonPolyRec]; exact hXm.sub_of_left hdeg
    · rw [DicksonPolyRec, natDegree_sub_eq_left_of_natDegree_lt hlt, hXd]

end G
end PadicSections
