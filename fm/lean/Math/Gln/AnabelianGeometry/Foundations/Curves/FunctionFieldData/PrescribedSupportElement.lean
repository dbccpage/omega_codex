import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.AdicValuationRing
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.IdealPowerPrincipal

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open IsDedekindDomain

section
variable {O K : Type} [CommRing O] [IsDomain O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K] [Finite (ClassGroup O)]

theorem exists_element_vanishing_at_primes (Cu : HeightOneSpectrum O → Prop) (d : O) (hd : d ≠ 0)
    (hCu : ∀ w, Cu w → d ∈ w.asIdeal) :
    ∃ s : O, s ≠ 0 ∧ (∀ w : HeightOneSpectrum O, s ∈ w.asIdeal ↔ Cu w) ∧
      (∃ (m : ℕ) (o : O), s * o = d ^ m) ∧
      ∀ x : K, (∀ w : HeightOneSpectrum O, ¬ Cu w → x ∈ AdicValuationSubring (K := K) w) →
        ∃ (N : ℕ) (b : O), algebraMap O K s ^ N * x = algebraMap O K b := by
  classical
  have hfin : {w : HeightOneSpectrum O | Cu w}.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {d}) ?_).subset ?_
    · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hd
    · intro w hw
      show w.asIdeal ∣ Ideal.span {d}
      rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
      exact hCu w hw
  let C := hfin.toFinset
  let I : Ideal O := C.inf fun w => w.asIdeal
  have hdI : d ∈ I := by
    have : Ideal.span {d} ≤ I := Finset.le_inf fun w hw => by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hCu w (hfin.mem_toFinset.1 hw)
    exact this (Ideal.subset_span rfl)
  have hI0 : I ≠ ⊥ := fun h => hd (by rw [h] at hdI; exact (Ideal.mem_bot).1 hdI)
  have hIle : ∀ w : HeightOneSpectrum O, I ≤ w.asIdeal ↔ Cu w := by
    intro w
    constructor
    · intro h
      obtain ⟨w', hw', hle⟩ := (Ideal.IsPrime.inf_le' (hp := w.isPrime)).1 h
      have : w' = w := HeightOneSpectrum.ext
        (((HeightOneSpectrum.isMaximal w').eq_of_le w.isPrime.ne_top hle))
      rw [← this]
      exact hfin.mem_toFinset.1 hw'
    · intro h
      exact Finset.inf_le (hfin.mem_toFinset.2 h)
  obtain ⟨n, hn, s, hs⟩ := exists_pow_eq_span_singleton_of_finite_classGroup I hI0
  have hsI : ∀ N : ℕ, s ^ N ∈ I ^ N := fun N => by
    have : s ∈ I := by
      have h1 : s ∈ I ^ n := by rw [hs]; exact Ideal.subset_span rfl
      exact Ideal.pow_le_self (Nat.pos_iff_ne_zero.1 hn) h1
    exact Ideal.pow_mem_pow this N
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl] at hs
    exact pow_ne_zero n hI0 hs
  refine ⟨s, hs0, ?_, ?_, ?_⟩
  · intro w
    rw [← hIle w]
    constructor
    · intro h
      have : I ^ n ≤ w.asIdeal := by
        rw [hs, Ideal.span_le, Set.singleton_subset_iff]; exact h
      exact w.isPrime.le_of_pow_le this
    · intro h
      have : I ^ n ≤ w.asIdeal := le_trans (Ideal.pow_le_self (Nat.pos_iff_ne_zero.1 hn)) h
      rw [hs, Ideal.span_le, Set.singleton_subset_iff] at this
      exact this
  · have : d ^ n ∈ Ideal.span {s} := by rw [← hs]; exact Ideal.pow_mem_pow hdI n
    obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨n, o, by rw [mul_comm]; exact ho⟩
  · intro x hx
    obtain ⟨N, hN⟩ := exists_ideal_pow_mul_mem_range_algebraMap (K := K) I x (fun w hw => hx w (fun h => hw ((hIle w).2 h)))
    obtain ⟨b, hb⟩ := hN (s ^ N) (hsI N)
    exact ⟨N, b, by rw [← map_pow]; exact hb⟩

end

end Hzk
end G
end PadicSections
