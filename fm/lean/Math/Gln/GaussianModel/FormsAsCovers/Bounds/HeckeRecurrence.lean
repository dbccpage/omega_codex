import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace FormsAsCovers.Bound

open Polynomial Filter Topology

def withRoots (s : Multiset ℂ) : ℂ[X] := (s.map fun z => X - C z).prod

structure SatisfiesRecurrence (s : Multiset ℂ) (L : ℂ[X] →ₗ[ℂ] ℂ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  zero (q) : L (q * withRoots s) = 0
  first : ∀ j < s.card, ‖L (X ^ j)‖ ≤ a

variable {s : Multiset ℂ} {L : ℂ[X] →ₗ[ℂ] ℂ} {a : ℝ} {z : ℂ} {m : ℕ}

def differ (z : ℂ) (L : ℂ[X] →ₗ[ℂ] ℂ) : ℂ[X] →ₗ[ℂ] ℂ := L ∘ₗ .mulRight ℂ (X - C z)

theorem differ_pow (j : ℕ) : differ z L (X ^ j) = L (X ^ (j + 1)) - z * L (X ^ j) := by
  rw [← smul_eq_mul, ← L.map_smul, ← L.map_sub, smul_eq_C_mul]; exact congrArg L (by simp only [LinearMap.mulRight_apply]; ring)

theorem SatisfiesRecurrence.differ (h : SatisfiesRecurrence (z ::ₘ s) L a) (u : ‖z‖ ≤ 1) : SatisfiesRecurrence s (differ z L) (2 * a) where
  nonneg := mul_nonneg zero_le_two h.nonneg
  zero q := (congrArg L (by simp [withRoots]; ring)).trans (h.zero q)
  first j l := by
    grw [differ_pow, norm_sub_le, norm_mul, u, h.first j (by simp; omega), h.first (j + 1) (by simpa)]; linarith

theorem norm_le_of_differ {b : ℝ} (u : ‖z‖ ≤ 1) (j : ℕ) (h : ∀ i < j, ‖differ z L (X ^ i)‖ ≤ b) : ‖L (X ^ j)‖ ≤ ‖L (X ^ 0)‖ + j * b := by
  induction j with
  | zero => simp
  | succ j ih =>
    grw [← sub_add_cancel (L (X ^ (j + 1))) (z * L (X ^ j)), ← differ_pow, norm_add_le, norm_mul, u, h j (by omega), ih fun i _ => h i (by omega)]
    push_cast; linarith

theorem SatisfiesRecurrence.le_of_replicate (h : SatisfiesRecurrence (.replicate (m + 1) z) L a) (u : ‖z‖ ≤ 1) (j : ℕ) : ‖L (X ^ j)‖ ≤ (2 * (j + 1)) ^ m * a := by
  induction m generalizing L a j with
  | zero =>
    grw [norm_le_of_differ (b := 0) u j fun i _ => by simpa [withRoots] using (SatisfiesRecurrence.differ (s := 0) h u).zero (X ^ i), h.first 0 (by simp)]; simp
  | succ m ih =>
    have p := h.nonneg
    grw [norm_le_of_differ (b := (2 * (j + 1)) ^ m * (2 * a)) u j fun i l => (ih (SatisfiesRecurrence.differ h u) i).trans (by gcongr), h.first 0 (by simp)]
    have : (1 : ℝ) ≤ (2 * (j + 1)) ^ m := one_le_pow₀ (by linarith [j.cast_nonneg (α := ℝ)])
    rw [pow_succ]; nlinarith

theorem exists_satisfiesRecurrence_le (unit : ∀ z ∈ s, ‖z‖ ≤ 1) (mult : ∀ z, s.count z ≤ m + 1) :
    ∃ c : ℝ, ∀ L a, SatisfiesRecurrence s L a → ∀ j : ℕ, ‖L (X ^ j)‖ ≤ c * (j + 1) ^ m * a := by
  induction s using Multiset.strongInductionOn with | _ s ih =>
  by_cases! two : ∃ z ∈ s, ∃ w ∈ s, w ≠ z
  · obtain ⟨z, hz, w, hw, ne⟩ := two
    have key {z} (hz : z ∈ s) := ih _ (Multiset.erase_lt.2 hz) (fun w h => unit w (Multiset.mem_of_mem_erase h))
      fun w => (Multiset.count_le_of_le w (s.erase_le z)).trans (mult w)
    obtain ⟨c, hc⟩ := key hz
    obtain ⟨d, hd⟩ := key hw
    refine ⟨2 * (c + d) / ‖w - z‖, fun L a h j => ?_⟩
    have e : L (X ^ j) = (differ z L (X ^ j) - differ w L (X ^ j)) / (w - z) := by
      rw [differ_pow, differ_pow, eq_div_iff (sub_ne_zero.2 ne)]; ring
    grw [e, norm_div, norm_sub_le (differ z L _), hc _ _ (SatisfiesRecurrence.differ (by rwa [Multiset.cons_erase hz]) (unit z hz)) j,
      hd _ _ (SatisfiesRecurrence.differ (by rwa [Multiset.cons_erase hw]) (unit w hw)) j]
    exact le_of_eq (by ring)
  refine ⟨2 ^ m, fun L a h j => ?_⟩
  have p := h.nonneg
  obtain rfl | ⟨z, hz⟩ := s.empty_or_exists_mem
  · rw [show L (X ^ j) = 0 by simpa [withRoots] using h.zero (X ^ j), norm_zero]; positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Multiset.card_pos_iff_exists_mem.2 ⟨z, hz⟩).ne'
  obtain rfl := Multiset.eq_replicate.2 ⟨hk, two z hz⟩
  grw [h.le_of_replicate (unit z hz), ← mul_pow]
  gcongr
  · linarith [j.cast_nonneg (α := ℝ)]
  · simpa using mult z

theorem exists_recurrence_bound (unit : ∀ z ∈ s, ‖z‖ ≤ 1) (mult : ∀ z, s.count z ≤ m + 1) :
    ∃ c : ℝ, ∀ {ι : Type*} (l : Filter ι) (u : ι → ℕ → ℂ) (a : ι → ℝ), 0 ≤ a → (∀ i, ∀ j < s.card, ‖u i j‖ ≤ a i) →
      (∀ j, Tendsto (fun i => (withRoots s).sum fun k h => h * u i (j + k)) l (𝓝 0)) →
        ∀ j : ℕ, ∀ ε > 0, ∀ᶠ i in l, ‖u i j‖ ≤ c * (j + 1) ^ m * a i + ε := by
  obtain ⟨c, hc⟩ := exists_satisfiesRecurrence_le unit mult
  refine ⟨c, fun l u a p first lim j ε pos => ?_⟩
  let L (i) : ℂ[X] →ₗ[ℂ] ℂ := lsum fun k => .mulRight ℂ (u i k)
  have mono (i k z) : L i (monomial k z) = z * u i k := by simp [L]
  have pow (i k) : L i (X ^ k) = u i k := by rw [X_pow_eq_monomial, mono, one_mul]
  have monic : (withRoots s).Monic := monic_multiset_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  have null (q) : Tendsto (fun i => L i (withRoots s * q)) l (𝓝 0) := by
    induction q using Polynomial.induction_on' with
    | add p q x y => simpa [mul_add] using x.add y
    | monomial j z =>
      refine (zero_mul z ▸ (lim j).mul_const z).congr fun i => ?_
      conv_rhs => rw [← (withRoots s).sum_monomial_eq]
      simp only [Polynomial.sum, Finset.sum_mul, map_sum, monomial_mul_monomial, mono, add_comm j, mul_right_comm]
  filter_upwards [(null (X ^ j /ₘ withRoots s)).norm.eventually_le_const (u := ε) (by simpa)] with i small
  rw [← pow, ← modByMonic_add_div (X ^ j) (withRoots s), map_add]
  refine norm_add_le_of_le (hc (L i ∘ₗ modByMonicHom (withRoots s)) (a i) ⟨p i, fun q => ?_, fun k lt => ?_⟩ j) small
  · simp [(modByMonic_eq_zero_iff_dvd monic).2 (dvd_mul_left _ q)]
  · rw [LinearMap.comp_apply, modByMonicHom_apply, (modByMonic_eq_self_iff monic).2 (degree_lt_degree (by simpa [withRoots])), pow]
    exact first i k lt

end FormsAsCovers.Bound
