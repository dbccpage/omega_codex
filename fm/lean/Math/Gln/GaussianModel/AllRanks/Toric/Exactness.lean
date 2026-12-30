import Gln.GaussianModel.AllRanks.Toric.IntersectionNumbers

noncomputable section

namespace Grand.Toric

open Finset GaussianFoundations
open Chow (of)

variable {E : Type} [AddCommGroup E] {α ι : Type*} [Lattice α] {N : (Val E → ℝ) → α} {P Q Z : Val E → ℝ} {X : α} {d : ℕ}

theorem sup_inf_sup_le_of_sup_inf_sup_le [IsModularLattice α] {a b c d : α} (h : (a ⊔ b) ⊓ (c ⊔ d) ≤ a ⊓ c ⊔ b ⊓ d) : (a ⊔ c) ⊓ (b ⊔ d) ≤ a ⊓ b ⊔ c ⊓ d := by
  have m (x y z : α) : x ⊓ (y ⊔ z) ≤ y ⊔ z ⊓ (x ⊔ y) := by rw [← sup_inf_assoc_of_le _ le_sup_right]; order
  have key {a b c d : α} (h : (a ⊔ b) ⊓ (c ⊔ d) ≤ a ⊓ c ⊔ b ⊓ d) : (a ⊔ c) ⊓ (b ⊔ d) ≤ a ⊓ b ⊔ c := by
    have p : a ⊓ (b ⊔ (c ⊔ d)) ≤ (a ⊓ c ⊔ b) ⊓ a := le_inf ((m ..).trans (by rw [inf_comm]; order)) inf_le_left
    rw [sup_inf_assoc_of_le _ inf_le_left] at p
    rw [inf_comm, sup_comm a]
    exact (m ..).trans (by rw [sup_assoc, sup_comm d]; order)
  have p := le_inf (key h) (key (a := b) (b := a) (c := d) (d := c) (by rwa [sup_comm b, sup_comm d, sup_comm (b ⊓ d)]) |>.trans' (inf_comm ..).le)
  rw [inf_comm b a, sup_inf_assoc_of_le _ (le_sup_left (b := d))] at p
  have q : a ⊓ b ⊓ (c ⊔ d) ≤ (b ⊓ d ⊔ a ⊓ c) ⊓ b := by order
  rw [sup_inf_assoc_of_le _ inf_le_left] at q
  have r : c ⊓ (d ⊔ a ⊓ b) ≤ (a ⊓ c ⊓ b ⊔ d) ⊓ c := le_inf ((m ..).trans (by order)) inf_le_left
  rw [sup_inf_assoc_of_le _ (by order), sup_comm d] at r
  order

def Saturated (N : (Val E → ℝ) → α) (P : Val E → ℝ) : Prop := ∀ φ, N (P + seg φ) ⊓ N (P + seg (-φ)) ≤ N P

structure SegExact (N : (Val E → ℝ) → α) : Prop where
  mono {P Q : Val E → ℝ} : IsPolytope P → IsPolytope Q → P ≤ Q → N P ≤ N Q
  saturated {P : Val E → ℝ} : IsPolytope P → Saturated N P
  span {P : Val E → ℝ} (φ : E) : IsPolytope P → N (P + seg φ + seg (-φ)) ≤ N (P + seg φ) ⊔ N (P + seg (-φ))

theorem le_of_saturated (h : ∀ P, IsPolytope P → Saturated N P) (z : IsZonotope Z) (p : IsPolytope P) (l : ∀ ψ ∈ points Z, X ≤ N (P + Z - lin ψ)) : X ≤ N P := by
  induction z generalizing P with
  | lin φ => simpa using l φ (mem_points.2 le_rfl)
  | add_seg _ φ ih =>
    refine le_trans (le_inf ?_ ?_) (h P p φ) <;> refine ih (by fun_prop) fun ψ m => ?_
    · convert l ψ (le_add_of_le_of_nonneg m (seg_nonneg φ)) using 2; ring
    · convert l _ (add_mem_points m (lin_le_seg φ)) using 2; rw [seg_neg, map_add]; ring

@[fun_prop] theorem _root_.Grand.IsPolytope.sub_lin (p : IsPolytope P) (φ : E) : IsPolytope (P - lin φ) := p.sub_unit φ

namespace SegExact

variable [Module ℚ E] (h : SegExact N)
include h

theorem le_of_cover [Finite ι] {Q : ι → Val E → ℝ} (p : IsPolytope P) (q : ∀ i, IsPolytope (Q i)) (l : ∀ i, X ≤ N (Q i)) (c : ∀ G, ∃ i, Q i G ≤ P G) : X ≤ N P := by
  obtain ⟨Z, z, c⟩ := exists_cover (fun i => (q i).toric.sub p.toric) (by simpa using c)
  refine le_of_saturated @h.saturated z p fun ψ m => ?_
  obtain ⟨i, c⟩ := c 0 .zero ψ (by simpa)
  exact (l i).trans (h.mono (q i) ((p.add z.polytope).sub_lin ψ) (by linear_combination c))

theorem inf (p : IsPolytope P) (q : IsPolytope Q) (m : IsPolytope (P ⊓ Q)) : N (P ⊓ Q) = N P ⊓ N Q :=
  le_antisymm (le_inf (h.mono m p inf_le_left) (h.mono m q inf_le_right)) (h.le_of_cover (Q := ![P, Q]) m (by simp [p, q]) (by simp) (by simp [le_total]))

theorem sup [IsModularLattice α] (p : IsPolytope P) (q : IsPolytope Q) (m : IsPolytope (P ⊓ Q)) : N (P ⊔ Q) = N P ⊔ N Q := by
  refine le_antisymm ?_ (sup_le (h.mono p (p.sup q) le_sup_left) (h.mono q (p.sup q) le_sup_right))
  obtain ⟨Z, z, c⟩ := exists_cover (D := ![P ⊔ Q - P, P ⊔ Q - Q]) (Fin.forall_fin_two.2 ⟨(p.sup q).toric.sub p.toric, (p.sup q).toric.sub q.toric⟩) (by simp [le_total])
  have := z.polytope
  refine (le_of_saturated (N := fun Δ => N (P + Δ) ⊔ N (Q + Δ)) (fun Δ a φ => (sup_inf_sup_le_of_sup_inf_sup_le ?_).trans
    (by simpa only [add_assoc] using sup_le_sup (h.saturated (p.add a) φ) (h.saturated (q.add a) φ))) z .zero fun ψ k => ?_).trans (by simp)
  · have l {P} (p : IsPolytope P) : N (P + (Δ + seg φ)) ⊔ N (P + (Δ + seg (-φ))) ≤ N (P + (Δ + seg φ + seg (-φ))) :=
      sup_le (h.mono (by fun_prop) (by fun_prop) (by simp [seg_nonneg])) (h.mono (by fun_prop) (by fun_prop) (by simp [seg_nonneg]))
    have e {Δ} (a : IsPolytope Δ) : N (P + Δ) ⊓ N (Q + Δ) = N (P ⊓ Q + Δ) := by rw [← h.inf (p.add a) (q.add a) (inf_add P Q Δ ▸ m.add a), inf_add]
    grw [l p, l q, e (by fun_prop), e (by fun_prop), e (by fun_prop)]
    simpa only [add_assoc] using h.span φ (m.add a)
  · rcases Fin.exists_fin_two.1 (c 0 .zero ψ (by simpa)) with c | c <;> simp only [Matrix.cons_val] at c
    exacts [le_sup_of_le_left (h.mono (by fun_prop) (by fun_prop) (by linear_combination c)), le_sup_of_le_right (h.mono (by fun_prop) (by fun_prop) (by linear_combination c))]

theorem isValuation [IsModularLattice α] {r : α → ℝ} (move : ∀ P φ, IsPolytope P → r (N (P + lin φ)) = r (N P))
    (modular : ∀ P Q, IsPolytope P → IsPolytope Q → r (N P ⊔ N Q) + r (N P ⊓ N Q) = r (N P) + r (N Q)) : IsValuation fun P => r (N P) where
  move := move _
  cut {Δ P Q} a p q := by
    have b := a.add (p.sup q)
    have e : (Δ + P ⊔ Q + P) ⊓ (Δ + P ⊔ Q + Q) = Δ + P + Q := by rw [← add_inf]; linear_combination inf_add_sup P Q
    have m := e ▸ (a.add p).add q
    rw [← modular _ _ (b.add p) (b.add q), ← h.sup (b.add p) (b.add q) m, ← h.inf (b.add p) (b.add q) m, e, ← add_sup]

theorem exists_numbers [OrderBot α] [RankLattice α] (move : ∀ P φ, IsPolytope P → rk (N (P + lin φ)) = rk (N P))
    (bound : ∀ P, IsPolytope P → ∃ C, ∀ t : ℚ, 0 < t → rk (N ((t : ℝ) • P)) ≤ C * t ^ d) :
    ∃ Y : Numbers E d, ∀ P, IsPolytope P → Y.num (of P ^ d) / d.factorial = rk (N P) :=
  have := RankLattice.isModular (α := α)
  (h.isValuation move fun _ _ _ _ => rk_sup_add_inf ..).exists_numbers (fun _ _ p q l => rk_mono (h.mono p q l)) (by simpa only [abs_of_nonneg (rk_nonneg _)])

end SegExact

end Grand.Toric
