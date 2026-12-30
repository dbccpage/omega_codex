import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.ResidueTorsion
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.Reduction
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.IntegralCoeffDivisor
open Polynomial PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃ PadicSections.G.ArtinSchreierPicard.ResidueTorsion

variable {l : ℕ} [Fact l.Prime]

theorem coeff_prod (s : Multiset ℂ_[l]) (hs : ∀ r ∈ s, ‖r‖ ≤ 1) (n : ℕ) :
    ‖((s.map fun r => X - C r).prod).coeff n‖ ≤ 1 := by
  induction s using Multiset.induction_on generalizing n with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]; split_ifs <;> simp
  | cons a s ih =>
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a s)
    have ih' := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    rcases n with _ | n
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg, norm_neg, norm_mul]
      exact mul_le_one₀ (ih' 0) (norm_nonneg _) ha
    · rw [coeff_mul_X_sub_C]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih' n) ?_)
      rw [norm_neg, norm_mul]; exact mul_le_one₀ (ih' _) (norm_nonneg _) ha

theorem int_of_dvd (P : ℚ_[l][X]) (hP : P.Monic) (N : ℕ) (hN : 0 < N) (hd : P ∣ X ^ N - 1) (n : ℕ) :
    ‖P.coeff n‖ ≤ 1 := by
  set Q := P.map (algebraMap ℚ_[l] ℂ_[l])
  have hQm : Q.Monic := hP.map _
  have hQ := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQm IsAlgClosed.card_roots_eq_natDegree
  have hroots : ∀ r ∈ Q.roots, ‖r‖ ≤ 1 := by
    intro r hr
    have hQr : Q.IsRoot r := (mem_roots hQm.ne_zero).mp hr
    have hd' : Q ∣ X ^ N - 1 := by
      have := Polynomial.map_dvd (algebraMap ℚ_[l] ℂ_[l]) hd
      simpa using this
    obtain ⟨R, hR⟩ := hd'
    have : (r : ℂ_[l]) ^ N = 1 := by
      have h2 := congrArg (eval r) hR
      rw [eval_mul, hQr.eq_zero, zero_mul, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at h2
      exact h2
    exact (FrobeniusLiftReduction.norm_root hN this).le
  have h1 := coeff_prod Q.roots hroots n
  rw [hQ, coeff_map] at h1
  have e : ‖(algebraMap ℚ_[l] ℂ_[l]) (P.coeff n)‖ = ‖P.coeff n‖ := PadicComplex.norm_extends' l _
  rwa [e] at h1

end PadicSections.G.ArtinSchreierPicard.IntegralCoeffDivisor
