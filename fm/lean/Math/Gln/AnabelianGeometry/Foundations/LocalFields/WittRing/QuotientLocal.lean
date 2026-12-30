import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.LocalRing

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {p : ℕ} [Fact p.Prime]

theorem finite_quotient_span_prime_pow (W0 : Subring (PadicAlgCl p))
    (hR : ∀ x : ℤ_[p], ((x : ℚ_[p]) : PadicAlgCl p) ∈ W0) (f : ℕ) (b : Fin f → W0)
    (hb : ∀ x : W0, ∃ a : Fin f → ℤ_[p],
      (x : PadicAlgCl p) = ∑ i, ((a i : ℚ_[p]) : PadicAlgCl p) * (b i : PadicAlgCl p)) (κ : ℕ) :
    Finite (W0 ⧸ Ideal.span {(p : W0) ^ κ}) := by
  let F : (Fin f → Fin (p ^ κ)) → W0 ⧸ Ideal.span {(p : W0) ^ κ} := fun c =>
    Ideal.Quotient.mk _ (∑ i, ((c i : ℕ) : W0) * b i)
  refine Finite.of_surjective F fun y => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := hb x
  have hspec : ∀ i, ∃ c : ℤ_[p], c * (p : ℤ_[p]) ^ κ = a i - (PadicInt.appr (a i) κ : ℤ_[p]) := by
    intro i
    have := PadicInt.appr_spec κ (a i)
    rw [Ideal.mem_span_singleton'] at this
    exact this
  choose c hc using hspec
  refine ⟨fun i => ⟨PadicInt.appr (a i) κ, PadicInt.appr_lt _ _⟩, ?_⟩
  show Ideal.Quotient.mk _ _ = _
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  refine ⟨-∑ i, (⟨_, hR (c i)⟩ : W0) * b i, Subtype.ext ?_⟩
  have hai : ∀ i, ((a i : ℚ_[p]) : PadicAlgCl p) = (PadicInt.appr (a i) κ : PadicAlgCl p) +
      ((c i : ℚ_[p]) : PadicAlgCl p) * (p : PadicAlgCl p) ^ κ := by
    intro i
    have := congrArg (fun t : ℤ_[p] => ((t : ℚ_[p]) : PadicAlgCl p)) (hc i)
    push_cast at this ⊢
    linear_combination -this
  push_cast
  rw [ha, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hai i]
  ring

theorem isLocalRing_quotient_span_prime_pow (W0 : Subring (PadicAlgCl p)) (hnp : ¬ IsUnit (p : W0))
    (hloc : ∀ x : W0, IsUnit x ∨ (p : W0) ∣ x) (κ : ℕ) (hκ : 1 ≤ κ) :
    IsLocalRing (W0 ⧸ Ideal.span {(p : W0) ^ κ}) := by
  have := isLocalRing_of_isUnit_or_prime_dvd W0 hnp hloc
  have hne : Ideal.span {(p : W0) ^ κ} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, isUnit_pow_iff (by omega)]
    exact hnp
  have : Nontrivial (W0 ⧸ Ideal.span {(p : W0) ^ κ}) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

end Hzk
end G
end PadicSections
