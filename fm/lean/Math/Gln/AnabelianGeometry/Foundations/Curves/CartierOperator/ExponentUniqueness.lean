import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section

open Classical Finset

namespace PadicSections.G.SpecializationOfTerms

open PadicSections.G.ThetaVarieties

variable {Ω : Type} [Field Ω] (s : Sp Ω)

theorem to_uniq {a b b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a b') : b = b' := by
  obtain ⟨ha, rfl⟩ := h; obtain ⟨ha', rfl⟩ := h'; rfl

theorem to_zero : s.SpecializesTo₂ 0 0 := ⟨s.w.zero_mem, map_zero s.ρ⟩

theorem to_one : s.SpecializesTo₂ 1 1 := ⟨s.w.one_mem, map_one s.ρ⟩

theorem to_mul {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') : s.SpecializesTo₂ (a * a') (b * b') := by
  obtain ⟨ha, rfl⟩ := h; obtain ⟨ha', rfl⟩ := h'
  exact ⟨s.w.mul_mem _ _ ha ha', by rw [← map_mul]; rfl⟩

theorem to_add {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') : s.SpecializesTo₂ (a + a') (b + b') := by
  obtain ⟨ha, rfl⟩ := h; obtain ⟨ha', rfl⟩ := h'
  exact ⟨s.w.add_mem _ _ ha ha', by rw [← map_add]; rfl⟩

theorem to_pow {a b : Ω} (h : s.SpecializesTo₂ a b) (n : ℕ) : s.SpecializesTo₂ (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using to_one s
  | succ n ih => rw [pow_succ, pow_succ]; exact to_mul s ih h

theorem to_sum {ι : Type} (S : Finset ι) (a b : ι → Ω) (h : ∀ i ∈ S, s.SpecializesTo₂ (a i) (b i)) :
    s.SpecializesTo₂ (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  induction S using Finset.induction_on with
  | empty => simpa using to_zero s
  | insert x S hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact to_add s (h x (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem lower {u z c : Ω} (hu : u ≠ 0) (huz : s.SpecializesTo₂ u 0) {n n' : ℤ} (h : s.SpecializesTo₂ (z / u ^ n) c)
    (hn : n' < n) : s.SpecializesTo₂ (z / u ^ n') 0 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n - n' = d + 1 := ⟨(n - n' - 1).toNat, by omega⟩
  have hn0 : u ^ n ≠ 0 := zpow_ne_zero n hu
  have e : z / u ^ n' = z / u ^ n * u ^ (d + 1) := by
    have : n' = n - ((d : ℤ) + 1) := by omega
    rw [this, zpow_sub₀ hu]
    have : u ^ ((d : ℤ) + 1) = u ^ (d + 1) := by
      rw [← zpow_natCast]; push_cast; rfl
    rw [this]
    field_simp
  rw [e]
  have := to_mul s h (to_pow s huz (d + 1))
  simpa using this

theorem higher {u z c c' : Ω} (hu : u ≠ 0) (huz : s.SpecializesTo₂ u 0) {n n' : ℤ} (h : s.SpecializesTo₂ (z / u ^ n) c)
    (hc : c ≠ 0) (hn : n < n') (h' : s.SpecializesTo₂ (z / u ^ n') c') : False :=
  hc (to_uniq s h (lower s hu huz h' hn))

theorem term {u t b c : Ω} (hu : u ≠ 0) (ht : s.SpecializesTo₂ t t) {m : ℤ} (h : s.SpecializesTo₂ (b / u ^ m) c)
    (k r p : ℕ) : s.SpecializesTo₂ (b ^ p * u ^ k * t ^ r / u ^ ((p : ℤ) * m + k)) (c ^ p * t ^ r) := by
  have hm : u ^ m ≠ 0 := zpow_ne_zero m hu
  have hk : u ^ k ≠ 0 := pow_ne_zero k hu
  have e : b ^ p * u ^ k * t ^ r / u ^ ((p : ℤ) * m + k) = (b / u ^ m) ^ p * t ^ r := by
    rw [zpow_add₀ hu, zpow_natCast, mul_comm (p : ℤ) m, zpow_mul, zpow_natCast, div_pow]
    field_simp
  rw [e]; exact to_mul s (to_pow s h p) (to_pow s ht r)

theorem idx {p k k' : ℕ} (hp : 0 < p) (hk : k < p) (hk' : k' < p) {m m' : ℤ}
    (h : (p : ℤ) * m + k = (p : ℤ) * m' + k') : k = k' ∧ m = m' := by
  have h1 : (p : ℤ) * (m - m') = (k' : ℤ) - k := by linarith
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hk1 : (k : ℤ) < p := by exact_mod_cast hk
  have hk2 : (k' : ℤ) < p := by exact_mod_cast hk'
  have q1 : m - m' < 1 := by
    by_contra hh; push_neg at hh; nlinarith
  have q2 : -1 < m - m' := by
    by_contra hh; push_neg at hh; nlinarith
  have : m - m' = 0 := by omega
  rw [this, mul_zero] at h1
  constructor
  · omega
  · omega

end PadicSections.G.SpecializationOfTerms
