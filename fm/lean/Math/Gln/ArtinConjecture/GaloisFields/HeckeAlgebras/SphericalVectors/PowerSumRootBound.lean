import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.EulerProductConvergence
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.SatakeParameterBound

theorem exists_esymm (n : ℕ) (e : ℕ → ℂ) (h0 : e 0 = 1) :
    ∃ α : Multiset ℂ, α.card = n ∧ ∀ i ≤ n, α.esymm i = e i := by
  set P : ℂ[X] := ∑ i ∈ Finset.range (n + 1), C ((-1) ^ i * e i) * X ^ (n - i) with hP
  have hcoeff : ∀ j, P.coeff j = if j ≤ n then (-1) ^ (n - j) * e (n - j) else 0 := by
    intro j
    rw [hP, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hj
    · rw [Finset.sum_eq_single (n - j)]
      · rw [if_pos (by omega)]
      · intro b hb hne
        rw [if_neg]
        intro h
        apply hne
        have := Finset.mem_range.1 hb
        omega
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    · refine Finset.sum_eq_zero fun i hi => ?_
      rw [if_neg]
      have := Finset.mem_range.1 hi
      omega
  have hn1 : P.coeff n = 1 := by rw [hcoeff, if_pos le_rfl, Nat.sub_self, h0]; simp
  have hdeg : P.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff, if_neg (by exact_mod_cast (not_le.2 hN))]
  have hm : P.Monic := monic_of_natDegree_le_of_coeff_eq_one n hdeg hn1
  have hdeg' : P.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hn1]; exact one_ne_zero)
  have hcard : P.roots.card = P.natDegree := (splits_iff_card_roots.1 (IsAlgClosed.splits _))
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard
  refine ⟨P.roots, hcard.trans hdeg', fun i hi => ?_⟩
  have h1 := Multiset.prod_X_sub_C_coeff P.roots (k := n - i) (by rw [hcard, hdeg']; omega)
  rw [hprod, hcoeff, if_pos (by omega), hcard, hdeg', show n - (n - i) = i by omega] at h1
  have hne : ((-1 : ℂ) ^ i) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_left_cancel₀ hne h1).symm

theorem root_bd (α : Multiset ℂ) {C R : ℝ} (hR : 0 < R)
    (h : ∀ m : ℕ, 1 ≤ m → ‖ArtinGalois.Pair.ps α m‖ ≤ C * R ^ m) : ∀ a ∈ α, ‖a‖ ≤ R := by
  intro a ha
  refine ArtinGaloisProofs.InductionFunctionalEquation.eig_bound (T := α.toFinset) (C := C) (fun μ => α.count μ) (fun μ hμ => ?_) hR
    (fun m hm => ?_) a (Multiset.mem_toFinset.2 ha)
  · exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1 hμ)
  · have e : ArtinGalois.Pair.ps α m = ∑ μ ∈ α.toFinset, ((α.count μ : ℕ) : ℂ) * μ ^ m := by
      unfold ArtinGalois.Pair.ps
      rw [Finset.sum_multiset_map_count]
      simp [nsmul_eq_mul]
    rw [← e]
    exact h m hm

end ArtinGaloisProofs.SatakeParameterBound
