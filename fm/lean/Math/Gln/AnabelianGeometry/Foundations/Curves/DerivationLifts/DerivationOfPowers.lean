import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.RegularLiftExistence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem derOn_finset_sum {Ω : Type} [Field Ω] {L : Subfield Ω} {D : Ω → Ω} (hD : DerOn L D)
    {ι : Type} (I : Finset ι) (x : ι → Ω) (hx : ∀ i ∈ I, x i ∈ L) :
    (∑ i ∈ I, x i) ∈ L ∧ D (∑ i ∈ I, x i) = ∑ i ∈ I, D (x i) := by
  have hD0 : D 0 = 0 := by
    have := (hD 0 L.zero_mem 0 L.zero_mem).2.1
    rw [add_zero] at this
    linear_combination (-1 : Ω) * this
  induction I using Finset.induction_on with
  | empty => simp [hD0, L.zero_mem]
  | insert j I hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hxj := hx j (Finset.mem_insert_self _ _)
    refine ⟨L.add_mem hxj ih'.1, ?_⟩
    rw [(hD _ hxj _ ih'.1).2.1, ih'.2]

theorem derOn_pow_succ {Ω : Type} [Field Ω] {L : Subfield Ω} {D : Ω → Ω} (hD : DerOn L D)
    {y : Ω} (hy : y ∈ L) (n : ℕ) : y ^ n ∈ L ∧ D (y ^ (n + 1)) = ((n + 1 : ℕ) : Ω) * y ^ n * D y := by
  induction n with
  | zero => simp [L.one_mem]
  | succ n ih =>
    refine ⟨L.pow_mem hy _, ?_⟩
    rw [pow_succ y (n + 1), (hD _ (L.pow_mem hy _) _ hy).2.2, ih.2]
    push_cast; ring

theorem derOn_pow_char_eq_zero {p : ℕ} {Ω : Type} [Field Ω] [CharP Ω p] (hp : p.Prime) {L : Subfield Ω}
    {D : Ω → Ω} (hD : DerOn L D) {y : Ω} (hy : y ∈ L) : D (y ^ p) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [hm, (derOn_pow_succ hD hy m).2, ← hm, CharP.cast_eq_zero, zero_mul, zero_mul]

end PadicSections.G.Mv
