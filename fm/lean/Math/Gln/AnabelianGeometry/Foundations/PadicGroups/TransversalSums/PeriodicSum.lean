import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.PeriodicSumBox

theorem padicInt_eq_zero_of_forall_pow_dvd₇ {l : ℕ} [Fact l.Prime] (x : ℤ_[l])
    (h : ∀ k : ℕ, ∃ y : ℤ_[l], x = (l : ℤ_[l]) ^ k * y) : x = 0 := by
  have hb : ∀ k : ℕ, ‖x‖ ≤ ((l : ℝ)⁻¹) ^ k := by
    intro k
    obtain ⟨y, rfl⟩ := h k
    rw [norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ht : Filter.Tendsto (fun k : ℕ => ((l : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hl)
  have h0 : ‖x‖ ≤ 0 := ge_of_tendsto' ht hb
  exact norm_le_zero_iff.mp h0

theorem mod_eq_zero {l : ℕ} [Fact l.Prime] {Z : Type} [AddCommGroup Z] [Module ℤ_[l] Z]
    [Module.Free ℤ_[l] Z] (z : Z) (h : ∀ k : ℕ, ∃ w : Z, z = (l : ℤ_[l]) ^ k • w) : z = 0 := by
  let b := Module.Free.chooseBasis ℤ_[l] Z
  refine b.repr.injective ?_
  ext j
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine padicInt_eq_zero_of_forall_pow_dvd₇ _ fun k => ?_
  obtain ⟨w, rfl⟩ := h k
  exact ⟨b.repr w j, by simp⟩

theorem l_ne_zero (l : ℕ) [Fact l.Prime] : (l : ℤ_[l]) ≠ 0 := by
  exact_mod_cast (Fact.out : l.Prime).ne_zero

theorem smul_cancel {l : ℕ} [Fact l.Prime] {Z : Type} [AddCommGroup Z] [Module ℤ_[l] Z]
    [Module.Free ℤ_[l] Z] (k : ℕ) {a b : Z}
    (h : (l : ℤ_[l]) ^ k • a = (l : ℤ_[l]) ^ k • b) : a = b :=
  smul_right_injective Z (pow_ne_zero k (l_ne_zero l)) h

theorem box_uniq {l : ℕ} [Fact l.Prime] (K : ℕ) {c c' : ℕ} (hc : c < l ^ K) (hc' : c' < l ^ K)
    (w : ℤ_[l]) (h : (c : ℤ_[l]) - c' = (l : ℤ_[l]) ^ K * w) : c = c' := by
  have h1 := congrArg (PadicInt.toZModPow K) h
  simp only [map_sub, map_natCast, map_mul, map_pow] at h1
  have hz : ((l : ZMod (l ^ K)) ^ K) = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  rw [hz, zero_mul, sub_eq_zero] at h1
  have h2 := congrArg ZMod.val h1
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h2

theorem box_ex {l : ℕ} [Fact l.Prime] (K : ℕ) (x : ℤ_[l]) :
    ∃ c : ℕ, c < l ^ K ∧ ∃ w : ℤ_[l], x - c = (l : ℤ_[l]) ^ K * w := by
  refine ⟨x.appr K, PadicInt.appr_lt x K, ?_⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec K x)
  exact ⟨w, by rw [← hw, mul_comm]⟩

theorem sum_range_periodic {N : Type} [AddCommMonoid N] (φ : ℕ → N) (a : ℕ)
    (hφ : ∀ c, φ (c + a) = φ c) (b : ℕ) :
    ∑ c ∈ Finset.range (a * b), φ c = b • ∑ c ∈ Finset.range a, φ c := by
  have hp : ∀ q c, φ (a * q + c) = φ c := by
    intro q
    induction q with
    | zero => intro c; simp
    | succ q ih =>
      intro c
      rw [show a * (q + 1) + c = (a * q + c) + a by ring, hφ, ih]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a * (b + 1) = a * b + a by ring, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    exact Finset.sum_congr rfl fun c _ => hp b c

end PadicSections.G.PeriodicSumBox
