import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.SiuInequality

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Limit FormsAsCovers.Graph
variable {d m : ℕ} {P : Type} [Meets d P] {Q H M z : P → ℝ} {F G : P → P} {α χ χ' : ℝ}

theorem BoundedAgainstNefCost.comp (a : BoundedAgainstNefCost Q (cl H) 1 α) (q : IsConvex Q) (h : IsConvex H) (s : Scales F χ) (t : Scales G χ') (inv : F ∘ G = id) :
    BoundedAgainstNefCost (Q ∘ F) (cl (H ∘ F)) 1 α := by
  refine ⟨by simpa using Made.pow (s.convex h) 1, a.nonneg, fun n => le_of_mul_le_mul_left ?_ t.pos⟩
  obtain ⟨_, n, p⟩ := t.exists_pulls n
  rw [pow_one, mul_left_comm, ← t.deg_eq (p.cons (s.convex h).isDivisor), ← t.deg_eq (p.cons (s.convex q).isDivisor)]
  simpa [Function.comp_assoc, inv] using a.le n

theorem Hodge.exists_upper (h : Hodge P) (dim : d = 2 * m + 1) (q : IsConvex Q) (big : 0 < deg (cl Q ^ (d + 1))) (hM : IsConvex M) (hz : IsConvex z) :
    ∃ C, ∀ {F G : P → P} {r s χ : ℝ}, 0 < r → Scales F (r ^ (m + 1))⁻¹ → Scales G χ → G ∘ F = id → F ∘ G = id → z ∘ F = z →
      deg (cl (Q ∘ F) * cl Q ^ d) ≤ s → deg (cl (Q ∘ G) * cl Q ^ d) ≤ s * r → ∀ x, x = cl M ^ m * cl (M ∘ F) ^ m →
        8 * dot x M M * dot x M z * dot x M (M ∘ F) * dot x (M ∘ F) z ≤ C * s ^ (4 * m + 1) / r := by
  obtain ⟨C, cost⟩ := h.exists_boundedAgainstNefCost q big
  obtain ⟨⟨A, a⟩, B, b⟩ : (∃ A, BoundedAgainstNefCost Q (cl M) 1 A) ∧ ∃ B, BoundedAgainstNefCost Q (cl z) 1 B := ⟨⟨_, cost hM le_rfl⟩, _, cost hz le_rfl⟩
  refine ⟨8 * A ^ (8 * m + 6) * B ^ 2 * C ^ (4 * m + 1) * deg (cl Q ^ (d + 1)) ^ 4, fun {F G r s χ} pos f g inv inv' fixed le le' x e => ?_⟩
  have w := (a.comp q hM f g inv').trans (cost (f.convex q) le)
  have w' := (a.comp q hM g f inv).trans (cost (g.convex q) le')
  have c := (a.pow q m).mul q (w.pow q m)
  have eq := f.deg_eq ((((Pulls.pow (g.convex hM).isDivisor m).mul (.pow hM.isDivisor m)).cons hz.isDivisor).cons hM.isDivisor)
  rw [Function.comp_assoc, inv, Function.comp_id, fixed] at eq
  rw [← e] at c eq
  have bound {x j α} (c : BoundedAgainstNefCost Q x j α) (e : j = d + 1 := by omega) : |deg x| ≤ α * deg (cl Q ^ (d + 1)) := (abs_of_nonneg c.nef.deg_nonneg').trans_le (c.deg_le e)
  have mul {a b A B : ℝ} (x : |a| ≤ A) (y : |b| ≤ B) : |a * b| ≤ A * B := norm_mul_le_of_le (a₁ := a) (a₂ := b) x y
  have last := mul (abs_of_pos f.pos).le (bound (a.mul q (b.mul q ((w'.pow q m).mul q (a.pow q m)))))
  refine (le_of_abs_le (mul (mul (mul (mul (Nat.abs_ofNat 8).le (bound (a.mul q (a.mul q c))))
    (bound (a.mul q (b.mul q c)))) (bound (a.mul q (w.mul q c)))) (eq ▸ last))).trans_eq ?_
  generalize deg (cl Q ^ (d + 1)) = V
  field_simp; ring

end FormsAsCovers.Infinity.Phase
