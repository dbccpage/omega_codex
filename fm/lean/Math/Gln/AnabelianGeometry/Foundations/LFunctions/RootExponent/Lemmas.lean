import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootExponent.PowerSumConverse
import Gln.AnabelianGeometry.Foundations.LFunctions.RootExponent.ComparisonEstimate
import Gln.AnabelianGeometry.Foundations.LFunctions.RootExponent.InducedFunction

noncomputable section

open scoped Classical
open Filter Topology

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime]

theorem norm_card_pow_sub_one_lt_one {p : ℕ} (ka : Type) [Field ka] [Finite ka] [CharP ka p] (hp : p.Prime)
    (hlp : l ≠ p) : ‖(Nat.card ka : PadicAlgCl l) ^ (l - 1) - 1‖ < 1 := by
  have hl : l.Prime := Fact.out
  haveI := Fintype.ofFinite ka
  obtain ⟨n, -, hq⟩ := FiniteField.card ka p
  have hcop : Nat.Coprime (Nat.card ka) l := by
    rw [Nat.card_eq_fintype_card, hq]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes hp hl).2 (Ne.symm hlp))
  have hmod := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hl] at hmod
  have hge : 1 ≤ Nat.card ka ^ (l - 1) := Nat.one_le_pow _ _ Nat.card_pos
  have hdvd : l ^ 1 ∣ Nat.card ka ^ (l - 1) - 1 := by
    rw [pow_one]; exact (Nat.modEq_iff_dvd' hge).1 hmod.symm
  have e1 : (Nat.card ka : PadicAlgCl l) ^ (l - 1) - 1 =
      ((Nat.card ka ^ (l - 1) - 1 : ℕ) : PadicAlgCl l) := by
    rw [Nat.cast_sub hge]; simp
  rw [e1]
  refine lt_of_le_of_lt (padicAlgCl_norm_natCast_le_pow_of_dvd hdvd) ?_
  rw [pow_one]; exact PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l

theorem norm_pow_sub_one_lt_one_of_dvd (b : PadicAlgCl l) (r e : ℕ) (hb : ‖b‖ = 1) (hr : ‖b ^ r - 1‖ < 1)
    (hre : r ∣ e) : ‖b ^ e - 1‖ < 1 := by
  obtain ⟨t, rfl⟩ := hre
  rw [pow_mul]
  exact lt_of_le_of_lt (ultrametric_norm_pow_sub_one_le _ (by rw [norm_pow, hb, one_pow]) t) hr

theorem norm_pow_sub_one_lt_one_of_pow_eq (q : PadicAlgCl l) (hq : ‖q‖ ≤ 1) (hq1 : ‖q ^ (l - 1) - 1‖ < 1)
    (b : PadicAlgCl l) (o a0 e : ℕ) (hoe : o ∣ e) (hle : (l - 1) ∣ e)
    (h : b ^ (o * l ^ a0) = 1 ∨ b ^ (o * l ^ a0) = q ^ (o * l ^ a0)) : ‖b ^ e - 1‖ < 1 := by
  obtain ⟨t, rfl⟩ := hoe
  refine norm_sub_one_lt_of_norm_pow_prime_pow_sub_one_lt a0 ?_
  have hq' : ‖q ^ (o * t) - 1‖ < 1 := by
    obtain ⟨s, hs⟩ := hle
    rw [hs, pow_mul]
    exact lt_of_le_of_lt (ultrametric_norm_pow_sub_one_le _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq) s)
      hq1
  rcases h with h | h
  · rw [← pow_mul, show o * t * l ^ a0 = o * l ^ a0 * t by ring, pow_mul, h, one_pow, sub_self,
      norm_zero]
    exact one_pos
  · rw [← pow_mul, show o * t * l ^ a0 = o * l ^ a0 * t by ring, pow_mul, h, ← pow_mul,
      show o * l ^ a0 * t = o * t * l ^ a0 by ring, pow_mul]
    exact lt_of_le_of_lt (ultrametric_norm_pow_sub_one_le _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq) _)
      hq'

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isHecke_pow (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (hH : IsHecke M ch) (k : ℕ) : IsHecke M (ch ^ k) := by
  obtain ⟨⟨o, ho, hch⟩, h2, h3⟩ := hH
  refine ⟨⟨o, ho, fun x => ?_⟩, fun x hx => ?_, fun x h1 h1' => ?_⟩
  · rw [MonoidHom.pow_apply, ← pow_mul, mul_comm, pow_mul, hch, one_pow]
  · rw [MonoidHom.pow_apply, h2 x hx, one_pow]
  · rw [MonoidHom.pow_apply, h3 x h1 h1', one_pow]

theorem trivAt_pow (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (hT : TrivAt x0 ch) (k : ℕ) : TrivAt x0 (ch ^ k) := fun x hx => by
  rw [MonoidHom.pow_apply, hT x hx, one_pow]

theorem conductor_pow_subset (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (k : ℕ) :
    HeckeConductorPlaces M (ch ^ k) ⊆ HeckeConductorPlaces M ch := by
  intro v hv
  simp only [HeckeConductorPlaces, Finset.mem_filter] at hv ⊢
  refine ⟨hv.1, ?_⟩
  obtain ⟨x, hx1, hx2⟩ := hv.2
  exact ⟨x, hx1, fun h => hx2 (by rw [MonoidHom.pow_apply, h, one_pow])⟩

theorem orderOf_char_pow_dvd (ch : Ide ka K →* (PadicAlgCl l)ˣ) (o : ℕ) (hch : ∀ x, ch x ^ o = 1)
    (k : ℕ) : orderOf (ch ^ k) ∣ o := by
  refine orderOf_dvd_of_pow_eq_one (MonoidHom.ext fun x => ?_)
  rw [MonoidHom.pow_apply, MonoidHom.pow_apply, ← pow_mul, mul_comm, pow_mul, hch, one_pow,
    MonoidHom.one_apply]

theorem tendsto_mul_norm_prime_pow_sub_zero (B0 : ℝ) (a : ℕ) :
    Tendsto (fun N : ℕ => B0 * ‖(l : PadicAlgCl l)‖ ^ (N - a)) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l)).comp (tendsto_sub_atTop_nat a)
  simpa using h1.const_mul B0

end FunctionFieldLFunctionRoots
end G
end PadicSections
