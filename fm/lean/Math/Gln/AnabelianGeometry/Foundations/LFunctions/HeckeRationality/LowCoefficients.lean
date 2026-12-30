import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.PrincipalDivisorValues

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_natCard_eq_one_of_ne_char {l p : ℕ} [Fact l.Prime] (hp : p.Prime) (hlp : l ≠ p) (ka : Type) [Field ka]
    [Finite ka] [CharP ka p] : ‖(Nat.card ka : PadicAlgCl l)‖ = 1 := by
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨n, -, hn⟩ := FiniteField.card ka p
  have hc : l.Coprime (Nat.card ka) := by
    rw [Nat.card_eq_fintype_card, hn]
    exact Nat.Coprime.pow_right _ ((Nat.coprime_primes (Fact.out) hp).2 hlp)
  have h2 := PadicAlgCl.norm_extends (p := l) (Nat.card ka : ℚ_[l])
  rw [map_natCast] at h2
  rw [h2, Padic.norm_natCast_eq_one_iff]
  exact hc

theorem norm_character_eq_one_of_finite_order {l : ℕ} [Fact l.Prime] {G : Type*} [Monoid G] (ch : G →* (PadicAlgCl l)ˣ)
    (h : ∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1) (x : G) : ‖(ch x : PadicAlgCl l)‖ = 1 := by
  obtain ⟨n, hn, h⟩ := h
  have h2 : ‖(ch x : PadicAlgCl l)‖ ^ n = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, h x, Units.val_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h2

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem divisor_deg_nonneg_of_nonneg₃ {E : B.HDiv ka K} (hE : 0 ≤ E) : 0 ≤ E.deg := by
  unfold B.HDiv.deg
  exact Finsupp.sum_nonneg fun v _ => mul_nonneg (hE v) (Nat.cast_nonneg _)

theorem divisor_eq_zero_of_nonneg_of_deg_eq_zero₃ (hd : ∀ v : B.HPlace ka K, 1 ≤ v.deg) {E : B.HDiv ka K} (hE : 0 ≤ E)
    (h0 : E.deg = 0) : E = 0 := by
  unfold B.HDiv.deg Finsupp.sum at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (hE v) (Nat.cast_nonneg (v.deg))).1 h0
  ext v
  by_cases hv : v ∈ E.support
  · have := hall v hv
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · have := hd v; omega
  · simpa using hv

theorem cf_eq_zero_of_neg {R : Type} [CommRing R] (pi : B.HPlace ka K → Kˣ) (la : B.HDiv ka K → R)
    (ch : Ide ka K →* Rˣ) (f : Finset (B.HPlace ka K)) {j : ℤ} (hj : j < 0) : cf pi la ch f j = 0 := by
  unfold cf
  apply finsum_eq_zero_of_forall_eq_zero
  intro E
  rw [finsum_eq_if, if_neg]
  intro h
  have := divisor_deg_nonneg_of_nonneg₃ h.1
  omega

theorem cf_one_zero_eq_one {R : Type} [CommRing R] (hd : ∀ v : B.HPlace ka K, 1 ≤ v.deg)
    (pi : B.HPlace ka K → Kˣ) (ch : Ide ka K →* Rˣ) (f : Finset (B.HPlace ka K)) :
    cf pi (fun _ => (1 : R)) ch f 0 = 1 := by
  unfold cf
  have hs : {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = 0 ∧ ∀ v ∈ f, E v = 0} = {0} := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, -⟩; exact divisor_eq_zero_of_nonneg_of_deg_eq_zero₃ hd h1 h2
    · rintro rfl
      refine ⟨le_refl _, ?_, fun v _ => rfl⟩
      simp [B.HDiv.deg]
  have := finsum_mem_singleton (f := fun E : B.HDiv ka K => (1 : R) * (ch (piE pi E) : R)) (a := 0)
  rw [← hs] at this
  rw [show (∑ᶠ (E : B.HDiv ka K) (_ : 0 ≤ E ∧ E.deg = 0 ∧ ∀ v ∈ f, E v = 0),
      (1 : R) * (ch (piE pi E) : R)) = _ from this, piE_map_zero, map_one, Units.val_one, mul_one]

end FunctionFieldLFunctionRoots
end G
end PadicSections
