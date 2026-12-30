import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.MatrixNewtonIdentities
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.FactorialDivisibility

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem charpoly_newton_identities_holds : MatrixNewtonIdentities := by
  intro R _ n A k hk
  exact CharpolyNewtonIdentities.newton_identity_charpoly_coeff_trace_pow R n A k hk

theorem charpoly_map_eq_of_trace_pow_eq (l c n N : ℕ) (hl : l.Prime) (hc : 1 ≤ c)
    (hN : N = l ^ (c + padicValNat l n.factorial)) (hdv : l ^ c ∣ N)
    (A : Matrix (Fin n) (Fin n) (ZMod N)) (P : ℤ[X]) (t : ℕ → ℤ) (hPm : P.Monic)
    (hPd : P.natDegree = n)
    (hPN : ∀ k : ℕ, k ≤ n → (k : ℤ) * P.coeff (n - k) =
      -∑ i ∈ Finset.range k, P.coeff (n - k + i + 1) * t (i + 1))
    (htr : ∀ j : ℕ, 1 ≤ j → j ≤ n → (A ^ j).trace = ((t j : ℤ) : ZMod N)) :
    (A.map (ZMod.castHom hdv (ZMod (l ^ c)))).charpoly =
      P.map (Int.castRingHom (ZMod (l ^ c))) := by
  have hN1 : 1 < N := hN ▸ Nat.one_lt_pow (by omega) hl.one_lt
  have : Fact (1 < N) := ⟨hN1⟩
  set Q := A.charpoly with hQ
  set P' := P.map (Int.castRingHom (ZMod N)) with hP'
  set D := Q - P' with hD
  have hQm : Q.Monic := Matrix.charpoly_monic A
  have hQd : Q.natDegree = n := by
    rw [hQ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hP'm : P'.Monic := hPm.map _
  have hP'd : P'.natDegree = n := by rw [hP', hPm.natDegree_map, hPd]
  have hDn : D.coeff n = 0 := by
    have a1 := hQm.coeff_natDegree
    have a2 := hP'm.coeff_natDegree
    rw [hQd] at a1
    rw [hP'd] at a2
    rw [hD, coeff_sub, a1, a2, sub_self]
  have hs : ∀ k, 1 ≤ k → k ≤ n → (k : ZMod N) * D.coeff (n - k) =
      -∑ i ∈ Finset.range k, D.coeff (n - k + i + 1) * ((t (i + 1) : ℤ) : ZMod N) := by
    intro k hk1 hk
    have hQ' : (k : ZMod N) * Q.coeff (n - k) =
        -∑ i ∈ Finset.range k, Q.coeff (n - k + i + 1) * ((t (i + 1) : ℤ) : ZMod N) := by
      rw [hQ, CharpolyNewtonIdentities.newton_identity_charpoly_coeff_trace_pow (ZMod N) n A k hk]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [htr (i + 1) (by omega) (by omega)]
    have hP2 : (k : ZMod N) * P'.coeff (n - k) =
        -∑ i ∈ Finset.range k, P'.coeff (n - k + i + 1) * ((t (i + 1) : ℤ) : ZMod N) := by
      have h := congrArg (Int.castRingHom (ZMod N)) (hPN k hk)
      simp only [map_mul, map_neg, map_sum, map_natCast, eq_intCast] at h
      simp only [hP', coeff_map, eq_intCast]
      exact h
    simp only [hD, coeff_sub, sub_mul, Finset.sum_sub_distrib]
    linear_combination hQ' - hP2
  have hk := FactorialCancellationMod.factKill n (fun j => D.coeff j) (fun j => ((t j : ℤ) : ZMod N)) hDn hs
  have hnf : ∀ k, k ≤ n → (n.factorial : ZMod N) * D.coeff (n - k) = 0 := by
    intro k hkn
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hkn
    rw [hq, Nat.cast_mul, mul_comm (k.factorial : ZMod N), mul_assoc, hk k hkn, mul_zero]
  rw [Matrix.charpoly_map, ← hQ]
  have hPP : P.map (Int.castRingHom (ZMod (l ^ c))) =
      P'.map (ZMod.castHom hdv (ZMod (l ^ c))) := by
    rw [hP', Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [hPP, ← sub_eq_zero, ← Polynomial.map_sub, ← hD]
  ext j
  rw [coeff_map, coeff_zero]
  by_cases hj : j ≤ n
  · have e := hnf (n - j) (by omega)
    rw [show n - (n - j) = j by omega] at e
    set z := D.coeff j
    rw [← ZMod.intCast_zmod_cast z] at e ⊢
    have e2 : (((n.factorial : ℤ) * (ZMod.cast z : ℤ) : ℤ) : ZMod N) = 0 := by
      rw [Int.cast_mul, Int.cast_natCast]
      exact e
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e2
    have e2' : ((l ^ (c + padicValNat l n.factorial) : ℕ) : ℤ) ∣
        (n.factorial : ℤ) * (ZMod.cast z : ℤ) := by
      rw [← hN]
      exact e2
    have e3 := FactorialCancellationMod.valKill l c n hl _ e2'
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact e3
  · have h1 : D.natDegree ≤ n := by
      rw [hD]
      exact (natDegree_sub_le _ _).trans (by rw [hQd, hP'd, max_self])
    rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

theorem charpoly_mod_of_power_sums_holds : NewtonCharpolyModOfPowerSums := by
  intro l c n hl hc A P t hPm hPd hPN htr
  exact charpoly_map_eq_of_trace_pow_eq l c n _ hl hc rfl _ A P t hPm hPd hPN htr

end G
end PadicSections
