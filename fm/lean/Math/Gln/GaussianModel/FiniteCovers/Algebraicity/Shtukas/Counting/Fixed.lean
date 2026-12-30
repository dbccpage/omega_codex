import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Counting.DitheredReadings
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Counting.CellCounting
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.Shtuka₂.Count
open FiniteCoverTheory.Flags Real Equiv

namespace Dither
variable {X α : Type} [AddCommGroup X] {q : α → Setoid X} {B k : ℕ} {η : ℝ} {K : α → ℝ}
  (D : ∀ a, Dither (q a) B η k (K a))

abbrev Sample := X × ∀ a, (D a).E

def blur (a : α) : Setoid (Sample D) := Setoid.ker fun x => x.1 + (D a).v (x.2 a)

def act (x : X) (g : Fin B → Perm (∀ a, (D a).E)) : Perm (Sample D × Fin B) where
  toFun ω := ((ω.1.1 + ω.2.1 • x, g ω.2 ω.1.2), ω.2)
  invFun ω := ((ω.1.1 - ω.2.1 • x, (g ω.2).symm ω.1.2), ω.2)
  left_inv _ := by simp
  right_inv _ := by simp

def plain (x : X) := act D x fun _ => .refl _

def full (x : X) := act D x fun b => .piCongrRight fun a => (D a).turn x b

theorem isReading_blur (a : α) : IsEquipartitionReading (blur D a) :=
  (isChart_pair (f := fun x : Sample D => x.1 + (D a).v (x.2 a)) (g := Prod.snd)
    (Equiv.prodCongrLeft fun e : ∀ a, (D a).E => Equiv.addRight ((D a).v (e a))).bijective).isReading_of_isChart 0

variable [Finite X] [Fintype α] [NeZero B]

theorem ent_le (N : System) (hN : N.Exact) (a : α) {r : Setoid (Fin B)} (h : IsEquipartitionReading r) :
    ent ((blur D a).prod r) ≤ log (Nat.card X) + log B := by
  have p := isReading_blur D a
  rw [← N.size_read_sq (p.prod h), ← N.oplus_read p h, N.size_oplus_sq _ _ hN, N.len_read h, N.size_read_sq p,
    N.size_read_sq h, mul_zero, add_zero, h.ent_eq]
  refine add_le_add (IsEquipartitionReading.ent_ker p fun x => ?_).le (log_le_log ?_ ?_)
  · obtain ⟨e⟩ : Nonempty (∀ a, (D a).E) := inferInstance
    exact ⟨(x - (D a).v (e a), e), by simp⟩
  · exact Nat.cast_pos.2 Nat.card_pos
  · simpa using Nat.card_le_card_of_surjective (Quotient.mk r) Quotient.mk_surjective

theorem rare (x : X) (a : α) (r : Setoid (Fin B)) :
    ({ω | ¬ (blur D a).prod r (full D x ω) (plain D ((D a).rounding₂ x) ω)}.ncard : ℝ) ≤ η * Nat.card (Sample D × Fin B) := by
  classical
  let s := piSplitAt a fun a => (D a).E
  let e : Sample D × Fin B ≃ ((X × ∀ j : {j // j ≠ a}, (D j).E) × Fin B) × (D a).E :=
    ⟨fun ω => (((ω.1.1, (s ω.1.2).2), ω.2), (s ω.1.2).1), fun z => ((z.1.1.1, s.symm (z.2, z.1.1.2)), z.1.2),
      fun _ => by simp, fun _ => by simp⟩
  refine ncard_le_of_equiv e _ (fun z => (D a).bad x z.2) fun ω h k => h ⟨?_, r.refl _⟩
  change ω.1.1 + ω.2.1 • x + (D a).v ((D a).turn x ω.2 (ω.1.2 a)) = ω.1.1 + ω.2.1 • (D a).rounding₂ x + (D a).v (ω.1.2 a)
  rw [add_assoc, add_assoc, add_comm (_ • _), add_comm (_ • _)]
  exact congrArg _ k

end Dither

end FiniteCoverTheory.Shtuka₂.Count
