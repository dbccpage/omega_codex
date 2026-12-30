import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.SubmodulePowerGrading

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

def SpanPower {r : ℕ} (y : Fin (r + 1) → Ω) (m : ℕ) : Submodule F Ω :=
  Submodule.span F (Set.range y) ^ m

theorem one_le_W1 {r : ℕ} (y : Fin (r + 1) → Ω) (hy0 : y 0 = 1) :
    (1 : Submodule F Ω) ≤ Submodule.span F (Set.range y) := by
  rw [Submodule.one_eq_span, Submodule.span_le]
  rintro _ ⟨⟩
  exact Submodule.subset_span ⟨0, hy0⟩

theorem wp_mul_pre {r : ℕ} (y : Fin (r + 1) → Ω) {a b : ℕ} {u v : Ω} (hu : u ∈ SpanPower (F := F) y a)
    (hv : v ∈ SpanPower (F := F) y b) : u * v ∈ SpanPower (F := F) y (a + b) := by
  unfold SpanPower at *
  rw [pow_add]
  exact Submodule.mul_mem_mul hu hv

theorem one_mem_wp {r : ℕ} (y : Fin (r + 1) → Ω) (hy0 : y 0 = 1) (c : ℕ) :
    (1 : Ω) ∈ SpanPower (F := F) y c := by
  induction c with
  | zero => unfold SpanPower; rw [pow_zero]; exact Submodule.one_le.mp le_rfl
  | succ c ih =>
    have h1 : (1 : Ω) ∈ SpanPower (F := F) y 1 := by
      unfold SpanPower; rw [pow_one]; exact Submodule.subset_span ⟨0, hy0⟩
    simpa using wp_mul_pre y ih h1

theorem wp_mono {r : ℕ} (y : Fin (r + 1) → Ω) (hy0 : y 0 = 1) {a b : ℕ} (h : a ≤ b) :
    SpanPower (F := F) y a ≤ SpanPower y b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  intro x hx
  simpa using wp_mul_pre y hx (one_mem_wp y hy0 c)

theorem wp_mul {r : ℕ} (y : Fin (r + 1) → Ω) {a b : ℕ} {u v : Ω} (hu : u ∈ SpanPower (F := F) y a)
    (hv : v ∈ SpanPower (F := F) y b) : u * v ∈ SpanPower (F := F) y (a + b) := by
  unfold SpanPower at *
  rw [pow_add]
  exact Submodule.mul_mem_mul hu hv

theorem one_mem_spanPower_zero {r : ℕ} (y : Fin (r + 1) → Ω) : (1 : Ω) ∈ SpanPower (F := F) y 0 := by
  unfold SpanPower; rw [pow_zero]; exact Submodule.one_le.mp le_rfl

theorem adj_mem {r : ℕ} (y : Fin (r + 1) → Ω) (hy0 : y 0 = 1) (x : Ω)
    (hx : x ∈ Algebra.adjoin F (Set.range y)) : ∃ m, x ∈ SpanPower (F := F) y m := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨1, ?_⟩
    unfold SpanPower; rw [pow_one]; exact Submodule.subset_span hx
  | algebraMap c =>
    refine ⟨0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (one_mem_spanPower_zero y)
  | add x z _ _ hx hz =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hz
    exact ⟨a + b, add_mem (wp_mono y hy0 (Nat.le_add_right a b) ha)
      (wp_mono y hy0 (Nat.le_add_left b a) hb)⟩
  | mul x z _ _ hx hz =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hz
    exact ⟨a + b, wp_mul y ha hb⟩

def Gd {r d : ℕ} (y : Fin (r + 1) → Ω) (e : Fin d → Ω) (u : Ω) : Prop :=
  ∃ b : Ω, b ≠ 0 ∧ b ∈ Algebra.adjoin F (Set.range y) ∧ ∃ (α : ℕ) (w : Fin d → Ω),
    (∀ j, w j ∈ SpanPower (F := F) y α) ∧ b * u = ∑ j, w j * e j

theorem gd_rescale_of_mem_wp {r d : ℕ} (y : Fin (r + 1) → Ω) (hy0 : y 0 = 1) (e : Fin d → Ω) {u : Ω}
    {b : Ω} {α : ℕ} {w : Fin d → Ω} (hw : ∀ j, w j ∈ SpanPower (F := F) y α) (hb : b * u = ∑ j, w j * e j)
    (c : Ω) (hc : c ∈ Algebra.adjoin F (Set.range y)) :
    ∃ α' : ℕ, ∀ β, α' ≤ β → ∃ w' : Fin d → Ω, (∀ j, w' j ∈ SpanPower (F := F) y β) ∧
      c * b * u = ∑ j, w' j * e j := by
  obtain ⟨m, hm⟩ := adj_mem y hy0 c hc
  refine ⟨m + α, fun β hβ => ⟨fun j => c * w j, fun j => wp_mono y hy0 hβ (wp_mul y hm (hw j)), ?_⟩⟩
  rw [mul_assoc, hb, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem hasCommonDenominatorInSpan_zero {r d : ℕ} (y : Fin (r + 1) → Ω) (e : Fin d → Ω) : Gd (F := F) y e 0 :=
  ⟨1, one_ne_zero, Subalgebra.one_mem _, 0, fun _ => 0, fun _ => Submodule.zero_mem _, by simp⟩

theorem gd_basis_element {r d : ℕ} (y : Fin (r + 1) → Ω) (e : Fin d → Ω) (j : Fin d) :
    Gd (F := F) y e (e j) := by
  refine ⟨1, one_ne_zero, Subalgebra.one_mem _, 0, fun i => if i = j then 1 else 0, fun i => ?_, ?_⟩
  · by_cases h : i = j
    · simp only [h, if_true]; exact one_mem_spanPower_zero y
    · simp only [h, if_false]; exact Submodule.zero_mem _
  · simp

theorem hasCommonDenominatorInSpan_add {r d : ℕ} (y : Fin (r + 1) → Ω) (hy0 : y 0 = 1) (e : Fin d → Ω) {u v : Ω}
    (hu : Gd (F := F) y e u) (hv : Gd (F := F) y e v) : Gd (F := F) y e (u + v) := by
  obtain ⟨b, hb0, hbA, α, w, hw, hbu⟩ := hu
  obtain ⟨b', hb0', hbA', α', w', hw', hbv⟩ := hv
  obtain ⟨m1, hm1⟩ := gd_rescale_of_mem_wp y hy0 e hw hbu b' hbA'
  obtain ⟨m2, hm2⟩ := gd_rescale_of_mem_wp y hy0 e hw' hbv b hbA
  obtain ⟨w1, hw1, e1⟩ := hm1 (max m1 m2) (le_max_left _ _)
  obtain ⟨w2, hw2, e2⟩ := hm2 (max m1 m2) (le_max_right _ _)
  refine ⟨b' * b, mul_ne_zero hb0' hb0, mul_mem hbA' hbA, max m1 m2, fun j => w1 j + w2 j,
    fun j => add_mem (hw1 j) (hw2 j), ?_⟩
  have e3 : b' * b * (u + v) = b' * b * u + b * b' * v := by ring
  rw [e3, e1, e2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem hasCommonDenominatorInSpan_smul {r d : ℕ} (y : Fin (r + 1) → Ω) (hy0 : y 0 = 1) (e : Fin d → Ω) {u : Ω}
    (hu : Gd (F := F) y e u) (l : Ω) (hl : l ∈ IntermediateField.adjoin F (Set.range y)) :
    Gd (F := F) y e (l * u) := by
  obtain ⟨a, ha, b', hb', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hl
  by_cases h0 : b' = 0
  · rw [h0, div_zero, zero_mul]; exact hasCommonDenominatorInSpan_zero y e
  obtain ⟨b, hb0, hbA, α, w, hw, hbu⟩ := hu
  obtain ⟨m, hm⟩ := gd_rescale_of_mem_wp y hy0 e hw hbu a ha
  obtain ⟨w', hw', e1⟩ := hm m le_rfl
  refine ⟨b' * b, mul_ne_zero h0 hb0, mul_mem hb' hbA, m, w', hw', ?_⟩
  rw [← e1]
  field_simp

theorem hasCommonDenominatorInSpan_sum {r d : ℕ} (y : Fin (r + 1) → Ω) (hy0 : y 0 = 1) (e : Fin d → Ω) (s : Finset (Fin d))
    (l : Fin d → Ω) (hl : ∀ j, l j ∈ IntermediateField.adjoin F (Set.range y)) :
    Gd (F := F) y e (∑ j ∈ s, l j * e j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hasCommonDenominatorInSpan_zero y e
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hasCommonDenominatorInSpan_add y hy0 e (hasCommonDenominatorInSpan_smul y hy0 e (gd_basis_element y e j) (l j) (hl j)) ih

theorem exists_common_denominator_family {r d : ℕ} (y : Fin (r + 1) → Ω) (hy0 : y 0 = 1) (e : Fin d → Ω) :
    ∀ (s : ℕ) (u : Fin s → Ω), (∀ i, Gd (F := F) y e (u i)) →
    ∃ b : Ω, b ≠ 0 ∧ b ∈ Algebra.adjoin F (Set.range y) ∧ ∃ α : ℕ, ∀ i, ∃ w : Fin d → Ω,
      (∀ j, w j ∈ SpanPower (F := F) y α) ∧ b * u i = ∑ j, w j * e j := by
  intro s
  induction s with
  | zero =>
    intro u _
    exact ⟨1, one_ne_zero, Subalgebra.one_mem _, 0, fun i => Fin.elim0 i⟩
  | succ s ih =>
    intro u hu
    obtain ⟨b, hb0, hbA, α, hα⟩ := ih (fun i => u i.castSucc) (fun i => hu _)
    obtain ⟨b', hb0', hbA', α', w', hw', hb'u⟩ := hu (Fin.last s)
    obtain ⟨m1, hm1⟩ := gd_rescale_of_mem_wp y hy0 e hw' hb'u b hbA
    refine ⟨b * b', mul_ne_zero hb0 hb0', mul_mem hbA hbA', ?_⟩
    obtain ⟨m, hm⟩ := adj_mem y hy0 b' hbA'
    refine ⟨max m1 (m + α), fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact hm1 _ (le_max_left _ _)
    · obtain ⟨w, hw, hbu⟩ := hα i
      obtain ⟨m2, hm2⟩ := gd_rescale_of_mem_wp y hy0 e hw hbu b' hbA'
      refine ⟨fun j => b' * w j, fun j => wp_mono y hy0 (le_max_right _ _) (wp_mul y hm (hw j)), ?_⟩
      have : b * b' * u i.castSucc = b' * (b * u i.castSucc) := by ring
      rw [this, hbu, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)

end PadicSections.G.SubmodulePowerGrading
