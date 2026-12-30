import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.PeriodicPointValues

noncomputable section

namespace PadicSections
namespace G
namespace OrbitInterpolation

open B V Function FiniteOrbitPeriodicity

variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] (X : FrobeniusTwistData₂ kb F)

theorem sum_dvd (d m : ℕ) (hd : 0 < d) (y : ℕ → kb) :
    ∑ j ∈ Finset.range (d * m), (if d ∣ j then y j else 0) = ∑ i ∈ Finset.range m, y (d * i) := by
  classical
  rw [← Finset.sum_filter]
  have : (Finset.range (d * m)).filter (fun j => d ∣ j) = (Finset.range m).image (d * ·) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, i, rfl⟩
      exact ⟨i, Nat.lt_of_mul_lt_mul_left hj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hi hd, dvd_mul_right d i⟩
  rw [this, Finset.sum_image]
  intro i _ j _ h
  exact Nat.eq_of_mul_eq_mul_left hd h

theorem shift {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) (hf : f m = f 0) :
    ∑ i ∈ Finset.range m, f (i + 1) = ∑ i ∈ Finset.range m, f i := by
  have h1 := Finset.sum_range_succ f m
  have h2 := Finset.sum_range_succ' f m
  rw [hf] at h1
  linear_combination h1 - h2

theorem dvd_sub_iff {d M j : ℕ} (hdM : d ∣ M) (hj : j ≤ M) : d ∣ M - j ↔ d ∣ j := by
  constructor
  · intro h
    have := Nat.dvd_sub hdM h
    rwa [Nat.sub_sub_self hj] at this
  · intro h; exact Nat.dvd_sub hdM h

theorem psi_exists (D0 : HDiv kb F) (hpush : HDiv.push X.s D0 = D0) (hT : ∀ W ∈ X.T, D0 W = 0)
    (hdeg : 2 * (X.g : ℤ) - 2 < HDiv.deg D0 - X.T.card) :
    ∃ ψ : kb → F, (∀ x y, ψ (x + y) = ψ x + ψ y) ∧
      (∀ c x, c ^ X.Q = c → ψ (c * x) = algebraMap kb F c * ψ x) ∧
      ∀ x, x ^ (X.Q ^ X.d) = x → InL D0 (ψ x) ∧ X.s.σ (ψ x) = ψ x ∧ IsValueAtPlace X.W0 (ψ x) x ∧
        ∀ W ∈ X.T, (¬ ∃ i, (HPlace.push X.s)^[i] X.W0 = W) → IsValueAtPlace W (ψ x) 0 := by
  classical
  obtain ⟨h, hL, h1, h0⟩ := RiemannRochInterpolation.h_exists X.fin X.gen X.T X.hW0 D0 hT hdeg
  have hper : h ∈ periodicPts (⇑X.s.σ) :=
    periodic_of_finite X.s.σ.injective (X.orbit_finite₂ h)
      (fun y hy => by obtain ⟨m, rfl⟩ := hy; exact ⟨m + 1, by rw [iterate_succ_apply']⟩) ⟨0, rfl⟩
  obtain ⟨Mh, hMh, hMhf⟩ := hper
  obtain ⟨M, hMdef⟩ : ∃ M, M = Mh * X.CommonPeriod := ⟨_, rfl⟩
  have hMpos : 0 < M := hMdef ▸ Nat.mul_pos hMh X.PT_pos
  have hdM : X.d ∣ M := hMdef ▸ Dvd.dvd.mul_left X.d_dvd_PT Mh
  obtain ⟨m, hm⟩ := hdM
  have hmpos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h' | h'
    · rw [h', mul_zero] at hm; omega
    · exact h'
  obtain ⟨a0, ha0, hc0⟩ := FiniteFieldGeneratorNonzeroTrace.trace_ne_exists X.Q X.hQ2 X.hQ0 X.d m X.d_pos hmpos
  obtain ⟨c0, hyp372⟩ : ∃ c, c = ∑ i ∈ Finset.range m, a0 ^ (X.Q ^ (X.d * i)) := ⟨_, rfl⟩
  rw [← hyp372] at hc0
  let hv : HPlace kb F → kb := fun V => if V = X.W0 then 1 else 0
  have hval : ∀ V ∈ X.T, IsValueAtPlace V h (hv V) := by
    intro V hV
    by_cases hV0 : V = X.W0
    · subst hV0; simpa [hv] using h1
    · simp only [hv, if_neg hV0]; exact ResidueValueDivisor.isVal_zero_iff_valuation_lt_one.2 (h0 V hV hV0)
  let α : kb → kb := fun x => x * a0 / c0
  let ψ : kb → F := fun x =>
    ∑ j ∈ Finset.range M, algebraMap kb F (α x ^ (X.Q ^ j)) * (⇑X.s.σ)^[j] h
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro x y
    simp only [ψ, ← Finset.sum_add_distrib, ← add_mul, ← map_add]
    apply Finset.sum_congr rfl; intro j _
    rw [← X.add_pow_Q_pow]
    simp only [α, add_mul, add_div]
  · intro c x hc
    simp only [ψ, Finset.mul_sum, ← mul_assoc, ← map_mul]
    apply Finset.sum_congr rfl; intro j _
    simp only [α]
    rw [mul_assoc, mul_div_assoc, mul_pow, X.pow_fix hc]
  · intro x hx
    have hc0fix : c0 ^ (X.Q ^ X.d) = c0 := by
      rw [hyp372, X.sum_pow]
      have e : ∀ i, (a0 ^ X.Q ^ (X.d * i)) ^ X.Q ^ X.d = a0 ^ X.Q ^ (X.d * (i + 1)) := fun i => by
        rw [← pow_mul, ← pow_add, Nat.mul_succ]
      simp only [e]
      exact shift (fun i => a0 ^ X.Q ^ (X.d * i)) m (by simp only [mul_zero, pow_zero, pow_one]; exact ha0)
    have hxM : x ^ (X.Q ^ M) = x := by rw [hm]; exact X.pow_fix_d hx m
    have ha0M : a0 ^ (X.Q ^ M) = a0 := by rw [hm]; exact ha0
    have hc0M : c0 ^ (X.Q ^ M) = c0 := by rw [hm]; exact X.pow_fix_d hc0fix m
    have hαM : α x ^ (X.Q ^ M) = α x := by simp only [α]; rw [div_pow, mul_pow, hxM, ha0M, hc0M]
    have hhM : (⇑X.s.σ)^[M] h = h := by rw [hMdef]; exact X.iter_fix_of hMhf X.CommonPeriod
    have hQj : ∀ j, X.Q ^ j ≠ 0 := fun j => pow_ne_zero _ (by have := X.hQ2; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact FrobeniusTwistData₂.inL_sum _ _ fun j _ => FrobeniusTwistData₂.inL_const_mul (X.inL_iterate_of_push_eq hpush hL j) _
    · simp only [ψ, map_sum, map_mul, X.frob, ← map_pow, ← pow_mul, ← pow_succ,
        ← iterate_succ_apply' (⇑X.s.σ)]
      exact shift (fun j => algebraMap kb F (α x ^ X.Q ^ j) * (⇑X.s.σ)^[j] h) M
        (by simp only [hαM, hhM, pow_zero, pow_one, iterate_zero, id])
    · have hW0M : (HPlace.push X.s)^[M] X.W0 = X.W0 := by rw [hMdef]; exact X.iter_PT X.hW0 Mh
      have hs := ResidueValueDivisor.isValue_sum (Finset.range M) _ _ (fun j hj =>
        X.term_val hv hval (Finset.mem_range.1 hj) X.hW0 hW0M (α x ^ X.Q ^ j))
      have e : ∑ j ∈ Finset.range M,
          α x ^ X.Q ^ j * hv ((HPlace.push X.s)^[M - j] X.W0) ^ X.Q ^ j = x := by
        have e1 : ∀ j ∈ Finset.range M, α x ^ X.Q ^ j * hv ((HPlace.push X.s)^[M - j] X.W0) ^ X.Q ^ j
            = if X.d ∣ j then α x ^ X.Q ^ j else 0 := by
          intro j hj
          have hjM : j ≤ M := (Finset.mem_range.1 hj).le
          have hiff : (HPlace.push X.s)^[M - j] X.W0 = X.W0 ↔ X.d ∣ j := by
            rw [← dvd_sub_iff ⟨m, hm⟩ hjM]
            exact isPeriodicPt_iff_minimalPeriod_dvd
          by_cases hdj : X.d ∣ j
          · rw [if_pos hdj]; simp only [hv, if_pos (hiff.2 hdj), one_pow, mul_one]
          · rw [if_neg hdj]; simp only [hv, if_neg (fun h' => hdj (hiff.1 h')), zero_pow (hQj j),
              mul_zero]
        rw [Finset.sum_congr rfl e1, hm, sum_dvd X.d m X.d_pos]
        have e2 : ∀ i ∈ Finset.range m, α x ^ X.Q ^ (X.d * i) = x * a0 ^ X.Q ^ (X.d * i) / c0 := by
          intro i _
          simp only [α]; rw [div_pow, mul_pow, X.pow_fix_d hx i, X.pow_fix_d hc0fix i]
        rw [Finset.sum_congr rfl e2, ← Finset.sum_div, ← Finset.mul_sum, ← hyp372,
          mul_div_cancel_right₀ x hc0]
      rw [e] at hs; exact hs
    · intro W hW hno
      have hWM : (HPlace.push X.s)^[M] W = W := by rw [hMdef]; exact X.iter_PT hW Mh
      have hs := ResidueValueDivisor.isValue_sum (Finset.range M) _ _ (fun j hj =>
        X.term_val hv hval (Finset.mem_range.1 hj) hW hWM (α x ^ X.Q ^ j))
      have e : ∑ j ∈ Finset.range M,
          α x ^ X.Q ^ j * hv ((HPlace.push X.s)^[M - j] W) ^ X.Q ^ j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjM : j ≤ M := (Finset.mem_range.1 hj).le
        have hne : (HPlace.push X.s)^[M - j] W ≠ X.W0 := by
          intro h'
          apply hno
          refine ⟨j, ?_⟩
          rw [← h', ← iterate_add_apply, show j + (M - j) = M by omega, hWM]
        simp only [hv, if_neg hne, zero_pow (hQj j), mul_zero]
      rw [e] at hs; exact hs

end OrbitInterpolation
end G
end PadicSections
