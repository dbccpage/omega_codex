import Mathlib

namespace AbsoluteGrothendieck.W71.Du
noncomputable section

variable {S : Type} [CommRing S] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem split_exact_identities_of_unimodular_ker (A : ι → κ → S) (ρ : ι → S) (c0 : ι) (hc : IsUnit (ρ c0))
    (h1 : ∀ r, ∑ t, A t r * ρ t = 0)
    (h2 : ∀ a : ι → S, ∑ t, a t * ρ t = 0 → ∃ φ : κ → S, ∀ t, a t = ∑ r, A t r * φ r)
    (h3 : ∀ φ : κ → S, (∀ t, ∑ r, A t r * φ r = 0) → φ = 0) :
    ∃ (N : κ → ι → S) (e : ι → S) (Φ : ι → κ → S),
      (∀ r' r, ∑ t, N r' t * A t r = if r' = r then 1 else 0) ∧
      ∀ t t', (if t = t' then (1 : S) else 0) = ρ t * e t' + ∑ r, Φ t r * A t' r := by
  obtain ⟨v, hv⟩ := hc
  let e : ι → S := Pi.single c0 (↑v⁻¹ : S)
  have he : ∑ t, e t * ρ t = 1 := by
    rw [Finset.sum_eq_single c0 (fun b _ hb => by simp [e, hb]) (by simp)]
    simp [e, ← hv]
  have ha : ∀ t, ∃ φ : κ → S, ∀ t', (if t = t' then (1 : S) else 0) - ρ t * e t' = ∑ r, A t' r * φ r := by
    intro t
    refine h2 _ ?_
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, he, mul_one]
    simp [ite_mul]
  choose φ hφ using ha
  refine ⟨fun r' t => φ t r', e, φ, ?_, fun t t' => ?_⟩
  · intro r' r
    have key : (fun r'' => ∑ t, A t r * φ t r'' - if r = r'' then 1 else 0) = 0 := by
      refine h3 _ fun t' => ?_
      simp only [mul_sub, Finset.sum_sub_distrib]
      have e1 : ∑ r'', A t' r'' * ∑ t, A t r * φ t r'' = ∑ t, A t r * ∑ r'', A t' r'' * φ t r'' := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [e1]
      simp only [← hφ, mul_sub, Finset.sum_sub_distrib]
      have e2 : ∑ t, A t r * (ρ t * e t') = e t' * ∑ t, A t r * ρ t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e2, h1 r, mul_zero, sub_zero]
      simp [mul_ite]
    have := congrFun key r'
    simp only [Pi.zero_apply, sub_eq_zero] at this
    rw [show (∑ t, φ t r' * A t r) = ∑ t, A t r * φ t r' from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, this]
    by_cases h : r' = r <;> simp [h, eq_comm]
  · rw [← sub_eq_iff_eq_add', hφ t t']
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem baseChange_surjective_and_ker_eq_line {S' : Type} [CommRing S'] (θ : S →+* S') (A : ι → κ → S) (ρ : ι → S)
    (N : κ → ι → S) (e : ι → S) (Φ : ι → κ → S)
    (hN : ∀ r' r, ∑ t, N r' t * A t r = if r' = r then 1 else 0)
    (hΦ : ∀ t t', (if t = t' then (1 : S) else 0) = ρ t * e t' + ∑ r, Φ t r * A t' r) :
    (∀ w : κ → S', ∃ h : ι → S', ∀ r, w r = ∑ t, h t * θ (A t r)) ∧
    ∀ h : ι → S', (∀ r, ∑ t, h t * θ (A t r) = 0) → ∃ f : S', ∀ t, h t = f * θ (ρ t) := by
  refine ⟨fun w => ⟨fun t => ∑ r', w r' * θ (N r' t), fun r => ?_⟩, fun h hh => ?_⟩
  · have : ∑ t, (∑ r', w r' * θ (N r' t)) * θ (A t r) = ∑ r', w r' * θ (∑ t, N r' t * A t r) := by
      simp only [Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    simp only [hN, apply_ite θ, map_one, map_zero, mul_ite, mul_one, mul_zero]
    simp
  · refine ⟨∑ t', h t' * θ (e t'), fun t => ?_⟩
    have e1 : h t = ∑ t', h t' * θ (if t = t' then 1 else 0) := by
      simp only [apply_ite θ, map_one, map_zero, mul_ite, mul_one, mul_zero]
      simp
    rw [e1]
    simp only [hΦ, map_add, map_mul, map_sum, mul_add, Finset.sum_add_distrib]
    have e2 : ∑ t', h t' * ∑ r, θ (Φ t r) * θ (A t' r) = ∑ r, θ (Φ t r) * ∑ t', h t' * θ (A t' r) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e2]
    simp only [hh, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

end
end AbsoluteGrothendieck.W71.Du
