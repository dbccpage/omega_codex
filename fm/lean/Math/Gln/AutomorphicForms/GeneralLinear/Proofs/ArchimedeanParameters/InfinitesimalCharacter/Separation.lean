import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CMComparison

open Filter Complex
open scoped Topology Classical

namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterSeparation
open GeneralLinearForms.ArchimedeanParameters

theorem split (A B : Multiset ℂ) (c : ℝ) (hA : ∀ z ∈ A, |z.re| < c) (hB : ∀ z ∈ B, |z.re| < c) :
    (A.map (· + (c : ℂ)) + B.map (· - (c : ℂ))).filter (fun z => 0 < z.re) = A.map (· + (c : ℂ)) ∧
    (A.map (· + (c : ℂ)) + B.map (· - (c : ℂ))).filter (fun z => ¬ 0 < z.re) = B.map (· - (c : ℂ)) := by
  have h1 : ∀ z ∈ A.map (· + (c : ℂ)), 0 < z.re := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    have := abs_lt.1 (hA y hy)
    simp only [Complex.add_re, Complex.ofReal_re]; linarith [this.1]
  have h2 : ∀ z ∈ B.map (· - (c : ℂ)), ¬ 0 < z.re := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    have := abs_lt.1 (hB y hy)
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith [this.2]
  constructor
  · rw [Multiset.filter_add, Multiset.filter_eq_self.2 h1, Multiset.filter_eq_nil.2 h2, add_zero]
  · rw [Multiset.filter_add, Multiset.filter_eq_nil.2 (fun z hz => not_not.2 (h1 z hz)), Multiset.filter_eq_self.2 h2, zero_add]

theorem main : ShiftedMultisetSeparation := by
  intro A B p h
  set T := A + B + p with hT
  set R : ℝ := (T.map fun z => |z.re|).sum + 1 with hR
  have hb : ∀ z ∈ T, |z.re| < R := by
    intro z hz
    have : |z.re| ≤ (T.map fun z => |z.re|).sum := by
      refine Multiset.single_le_sum (fun x hx => ?_) _ (Multiset.mem_map_of_mem _ hz)
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx
      exact abs_nonneg _
    linarith
  obtain ⟨l, hl, hl2⟩ := (h.and (eventually_ge_atTop ⌈2 * R⌉₊)).exists
  have hc : R ≤ (l : ℝ) / 2 := by
    have h1 : 2 * R ≤ (⌈2 * R⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 * R⌉₊ : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    linarith
  have e : ((l : ℂ) / 2) = (((l : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e] at hl
  have bA : ∀ z ∈ A, |z.re| < (l : ℝ) / 2 := fun z hz => lt_of_lt_of_le (hb z (by rw [hT]; simp [hz])) hc
  have bB : ∀ z ∈ B, |z.re| < (l : ℝ) / 2 := fun z hz => lt_of_lt_of_le (hb z (by rw [hT]; simp [hz])) hc
  have bp : ∀ z ∈ p, |z.re| < (l : ℝ) / 2 := fun z hz => lt_of_lt_of_le (hb z (by rw [hT]; simp [hz])) hc
  have s1 := split A B _ bA bB
  have s2 := split p p _ bp bp
  rw [hl] at s1
  constructor
  · have := s1.1.symm.trans s2.1
    exact Multiset.map_injective (add_left_injective _) this
  · have := s1.2.symm.trans s2.2
    exact Multiset.map_injective (sub_left_injective) this

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterSeparation
