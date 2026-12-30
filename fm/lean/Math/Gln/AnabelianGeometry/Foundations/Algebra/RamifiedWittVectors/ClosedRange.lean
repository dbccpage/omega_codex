import Mathlib

namespace PadicSections.G.WittRangeSaturated

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

theorem range_iff (f : R →+* S) (y : WittVector p S) :
    y ∈ Set.range (WittVector.map f) ↔ ∀ n, y.coeff n ∈ Set.range f := by
  constructor
  · rintro ⟨z, rfl⟩ n
    exact ⟨z.coeff n, (WittVector.map_coeff f z n).symm⟩
  · intro h
    choose c hc using h
    refine ⟨WittVector.mk p c, ?_⟩
    ext n
    rw [WittVector.map_coeff, WittVector.coeff_mk, hc]

theorem coeff_mul_pow [CharP S p] (t : WittVector p S) (m i : ℕ) (hi : i < m) :
    (t * (p : WittVector p S) ^ m).coeff i = 0 := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    rcases i with _ | i
    · exact WittVector.mul_charP_coeff_zero _
    · rw [WittVector.mul_charP_coeff_succ, ih i (by omega)]
      exact zero_pow hp.out.ne_zero

theorem coeff_add_mul_pow [CharP S p] (r t : WittVector p S) (m i : ℕ) (hi : i < m) :
    (r + t * (p : WittVector p S) ^ m).coeff i = r.coeff i := by
  have h := congrArg (fun z => (WittVector.truncate m z).coeff ⟨i, hi⟩)
    (show r + t * (p : WittVector p S) ^ m = r + t * (p : WittVector p S) ^ m from rfl)
  have h0 : WittVector.truncate m (t * (p : WittVector p S) ^ m) = 0 := by
    ext j
    rw [WittVector.coeff_truncate, coeff_mul_pow t m j j.2]
    simp
  have := WittVector.coeff_truncate (p := p) (n := m) (r + t * (p : WittVector p S) ^ m) ⟨i, hi⟩
  rw [← this, map_add, h0, add_zero, WittVector.coeff_truncate]

variable [CharP R p] [PerfectRing R p] [CharP S p] [PerfectRing S p]

theorem p_sat (f : R →+* S) (y : WittVector p S)
    (h : y * (p : WittVector p S) ∈ Set.range (WittVector.map f)) :
    y ∈ Set.range (WittVector.map f) := by
  rw [range_iff] at h ⊢
  intro n
  obtain ⟨a, ha⟩ := h (n + 1)
  rw [WittVector.mul_charP_coeff_succ] at ha
  obtain ⟨b, hb⟩ := surjective_frobenius R p a
  refine ⟨b, injective_frobenius S p ?_⟩
  rw [frobenius_def, frobenius_def, ← map_pow, ← frobenius_def, hb, ha]

omit [CharP R p] [PerfectRing R p] [PerfectRing S p] in
theorem closed (f : R →+* S) (y : WittVector p S)
    (h : ∀ m : ℕ, ∃ r, (p : WittVector p S) ^ m ∣ y - WittVector.map f r) :
    y ∈ Set.range (WittVector.map f) := by
  rw [range_iff]
  intro n
  obtain ⟨r, t, ht⟩ := h (n + 1)
  have e : y = WittVector.map f r + t * (p : WittVector p S) ^ (n + 1) := by
    rw [mul_comm, ← ht]; ring
  rw [e, coeff_add_mul_pow _ _ _ _ (by omega), WittVector.map_coeff]
  exact ⟨_, rfl⟩

end PadicSections.G.WittRangeSaturated
