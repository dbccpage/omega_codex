import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.FiniteSumBound

noncomputable section

open scoped Classical
open Filter Topology

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def Van : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], DivisorPlaceFiniteness ka K →
  ∀ (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    (∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1) →
  ∀ (Q : Type) [Group Q] [Fintype Q], IsPGroup l Q → ∀ (φ : HE.GK K →* Q) (y : Q → PadicAlgCl l)
    (δ : ℝ), 0 < δ → ∃ J : ℕ, ∀ m : ℕ, 1 ≤ m → l ^ J ∣ m →
      ‖tS pi S (fun g => y (φ g) - y 1) ch m‖ ≤ δ

theorem prime_pow_dvd_of_pow_add_dvd_mul_of_not_dvd (l : ℕ) (hl : l.Prime) (a s d k : ℕ) (hd : d ≠ 0) (hk : k ≠ 0)
    (h : l ^ (a + s) ∣ d * k) (hn : ¬ l ^ s ∣ k) : l ^ a ∣ d := by
  have hdk : d * k ≠ 0 := Nat.mul_ne_zero hd hk
  rw [hl.pow_dvd_iff_le_factorization hdk, Nat.factorization_mul hd hk] at h
  rw [hl.pow_dvd_iff_le_factorization hk] at hn
  rw [hl.pow_dvd_iff_le_factorization hd]
  simp only [Finsupp.add_apply] at h
  omega

theorem norm_natCast_le_norm_prime_pow_of_dvd (l : ℕ) [Fact l.Prime] (a d : ℕ) (h : l ^ a ∣ d) :
    ‖(d : PadicAlgCl l)‖ ≤ ‖(l : PadicAlgCl l)‖ ^ a := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)

end FunctionFieldLFunctionRoots
end G
end PadicSections
