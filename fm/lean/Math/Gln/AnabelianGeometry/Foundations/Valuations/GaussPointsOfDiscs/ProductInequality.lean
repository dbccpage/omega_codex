import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.NormOfProduct
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace GaussValuationMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

omit [Fact l.Prime] in
theorem prod_le {s : Multiset Ω} {u v : Ω → ℝ} (h0 : ∀ a ∈ s, 0 ≤ u a) (h : ∀ a ∈ s, u a ≤ v a) :
    (s.map u).prod ≤ (s.map v).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have h0' : ∀ x ∈ s, 0 ≤ u x := fun x hx => h0 x (Multiset.mem_cons_of_mem hx)
    have h' : ∀ x ∈ s, u x ≤ v x := fun x hx => h x (Multiset.mem_cons_of_mem hx)
    refine mul_le_mul (h a (Multiset.mem_cons_self a s)) (ih h0' h') ?_
      ((h0 a (Multiset.mem_cons_self a s)).trans (h a (Multiset.mem_cons_self a s)))
    exact Multiset.prod_nonneg fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; exact h0' y hy

omit [Fact l.Prime] in
theorem prod_lt {s : Multiset Ω} {u v : Ω → ℝ} {c : Ω} (hc : c ∈ s) (h0 : ∀ a ∈ s, 0 ≤ u a)
    (h : ∀ a ∈ s, u a ≤ v a) (hpos : ∀ a ∈ s, 0 < v a) (hlt : u c < v c) :
    (s.map u).prod < (s.map v).prod := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hc
  rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
  have hA := prod_le (s := t) (u := u) (v := v) (fun x hx => h0 x (Multiset.mem_cons_of_mem hx))
    (fun x hx => h x (Multiset.mem_cons_of_mem hx))
  have hB : 0 < (t.map v).prod := Multiset.prod_pos fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; exact hpos y (Multiset.mem_cons_of_mem hy)
  calc u c * (t.map u).prod ≤ u c * (t.map v).prod :=
        mul_le_mul_of_nonneg_left hA (h0 c (Multiset.mem_cons_self c t))
    _ < v c * (t.map v).prod := mul_lt_mul_of_pos_right hlt hB

theorem ineq {c r : Ω} (hc : c ∈ b.O) (hr : ‖b.j r‖ < 1) (s : Multiset Ω) (hcs : c ∈ s) :
    ‖b.j (s.map fun a => if ‖b.j (c - a)‖ ≤ ‖b.j r‖ then r else c - a).prod‖ <
      ‖b.j (s.map fun a => if a ∈ b.O then (1 : Ω) else -a).prod‖ := by
  rw [nprod, nprod]
  have hW1 : ∀ a, 1 ≤ ‖b.j (if a ∈ b.O then (1 : Ω) else -a)‖ := by
    intro a
    split_ifs with ha
    · rw [map_one, norm_one]
    · rw [map_neg, norm_neg]; exact (lt_of_not_ge fun hle => ha (norm_le_one_iff.1 hle)).le
  refine prod_lt hcs (fun a _ => norm_nonneg _) ?_ (fun a _ => lt_of_lt_of_le one_pos (hW1 a)) ?_
  · intro a _
    by_cases h1 : ‖b.j (c - a)‖ ≤ ‖b.j r‖
    · rw [if_pos h1]; linarith [hW1 a]
    · rw [if_neg h1]
      split_ifs with ha
      · rw [map_one, norm_one]; exact norm_le_one_iff.2 (b.O.sub_mem hc ha)
      · have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ b.O.zero_mem)
        have hai : a⁻¹ ∈ b.O := by
          rw [← norm_le_one_iff, map_inv₀, norm_inv]
          exact inv_le_one_of_one_le₀ (lt_of_not_ge fun hle => ha (norm_le_one_iff.1 hle)).le
        have hq : (c - a) * a⁻¹ ∈ b.O := by
          rw [sub_mul, mul_inv_cancel₀ ha0]; exact b.O.sub_mem (mul_mem hc hai) (one_mem _)
        have hq' := norm_le_one_iff.2 hq
        rw [map_mul, norm_mul, map_inv₀, norm_inv] at hq'
        have hpos : 0 < ‖b.j a‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 ha0)
        rw [map_neg, norm_neg]
        have := (mul_inv_le_iff₀ hpos).1 hq'
        rwa [one_mul] at this
  · rw [if_pos (by rw [sub_self, map_zero, norm_zero]; exact norm_nonneg _), if_pos hc, map_one, norm_one]
    exact hr

end GaussValuationMembership
end PadicSections.G.LocalCurveModels
