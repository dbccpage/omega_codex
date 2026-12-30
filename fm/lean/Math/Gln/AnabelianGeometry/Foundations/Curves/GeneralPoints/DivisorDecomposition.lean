import Mathlib

namespace PadicSections.G.DivisorWalk

open Finsupp

theorem walk {α : Type} (Pr : α → Prop) (e : ℕ → α) :
    ∀ m : ℕ, (∀ i < m, (Pr (e i) ↔ Pr (e (i + 1)))) → (Pr (e 0) ↔ Pr (e m))
  | 0, _ => Iff.rfl
  | m + 1, h => (walk Pr e m (fun i hi => h i (by omega))).trans (h m (by omega))

theorem dec_single {ι : Type} (P V : ι) (n : ℤ) : ∃ (m : ℕ) (a b : ℕ → ι),
    ∑ k ∈ Finset.range m, (single (a k) (1 : ℤ) - single (b k) 1) = single V n - n • single P 1 := by
  rcases Int.eq_nat_or_neg n with ⟨j, rfl | rfl⟩
  · refine ⟨j, fun _ => V, fun _ => P, ?_⟩
    rw [Finset.sum_const, Finset.card_range, smul_sub, Finsupp.smul_single, Finsupp.smul_single]
    ext x
    simp
  · refine ⟨j, fun _ => P, fun _ => V, ?_⟩
    rw [Finset.sum_const, Finset.card_range, smul_sub, Finsupp.smul_single, Finsupp.smul_single]
    ext x
    simp
    abel

theorem dec {ι : Type} (P : ι) (Δ : ι →₀ ℤ) : ∃ (m : ℕ) (a b : ℕ → ι),
    ∑ k ∈ Finset.range m, (single (a k) (1 : ℤ) - single (b k) 1) =
      Δ - (Δ.sum fun _ n => n) • single P 1 := by
  classical
  induction Δ using Finsupp.induction with
  | zero => exact ⟨0, fun _ => P, fun _ => P, by simp⟩
  | single_add V n f _ _ ih =>
    obtain ⟨m, a, b, h⟩ := ih
    obtain ⟨m', a', b', h'⟩ := dec_single P V n
    refine ⟨m' + m, fun i => if i < m' then a' i else a (i - m'),
      fun i => if i < m' then b' i else b (i - m'), ?_⟩
    rw [Finset.sum_range_add]
    have e1 : ∑ x ∈ Finset.range m', (single (if x < m' then a' x else a (x - m')) (1 : ℤ) -
        single (if x < m' then b' x else b (x - m')) 1) =
        ∑ x ∈ Finset.range m', (single (a' x) (1 : ℤ) - single (b' x) 1) :=
      Finset.sum_congr rfl fun x hx => by simp [Finset.mem_range.1 hx]
    have e2 : ∑ x ∈ Finset.range m, (single (if m' + x < m' then a' (m' + x) else a (m' + x - m'))
        (1 : ℤ) - single (if m' + x < m' then b' (m' + x) else b (m' + x - m')) 1) =
        ∑ x ∈ Finset.range m, (single (a x) (1 : ℤ) - single (b x) 1) :=
      Finset.sum_congr rfl fun x _ => by simp
    rw [e1, e2, h', h, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_smul]
    abel

end PadicSections.G.DivisorWalk
