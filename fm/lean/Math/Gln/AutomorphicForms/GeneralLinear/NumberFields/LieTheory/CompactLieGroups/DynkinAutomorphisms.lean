import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.TreeP
variable {V : Type} {D : SimpleGraph V}

theorem parent (t : D.IsTree) {u v w w' : V} (a : D.Adj v w) (a' : D.Adj v w') (e : D.dist u v = D.dist u w + 1) (e' : D.dist u v = D.dist u w' + 1) : w = w' := by
  obtain ⟨p, -, l⟩ := (t.connected u w).exists_path_of_dist
  obtain ⟨p', -, l'⟩ := (t.connected u w').exists_path_of_dist
  have := (t.existsUnique_path u v).unique ((p.concat a.symm).isPath_of_length_eq_dist (by simp [l, e])) ((p'.concat a'.symm).isPath_of_length_eq_dist (by simp [l', e']))
  exact (Walk.concat_inj this).1

theorem fix [Finite V] (t : D.IsTree) (φ : D ≃g D) (h : ∀ v, (∃! w, D.Adj v w) → φ v = v) (u : V) : φ u = u := by
  by_contra n
  obtain ⟨v, m, mx⟩ := Set.exists_max_image {v | φ v ≠ v} (D.dist u) (Set.toFinite _) ⟨u, n⟩
  have far (w) (l : D.dist u v < D.dist u w) : φ w = w := by_contra fun q => (mx w q).not_gt l
  have up (w) (a : D.Adj v w) : D.dist u v = D.dist u w + 1 := (t.dist_eq_dist_add_one_of_adj u a).resolve_right fun e => m (by
    have b : D.Adj w (φ v) := far w (by omega) ▸ φ.map_adj_iff.2 a.symm
    rcases t.dist_eq_dist_add_one_of_adj u b with e' | e'
    · exact parent t b a.symm e' e
    · exact φ.injective (far _ (by omega)))
  obtain ⟨p⟩ := t.connected v (φ v)
  have a := p.adj_snd (Walk.not_nil_of_ne (Ne.symm m))
  exact m (h v ⟨_, a, fun w b => parent t b a (up w b) (up _ a)⟩)

theorem leaf (φ : D ≃g D) (v : V) : (∃! w, D.Adj (φ v) w) ↔ ∃! w, D.Adj v w :=
  (φ.toEquiv.existsUnique_congr fun _ => φ.map_adj_iff.symm).symm

theorem dvd [Finite V] (t : D.IsTree) : Nat.card (D ≃g D) ∣ (Nat.card {v // ∃! w, D.Adj v w}).factorial := by
  let f : (D ≃g D) →* Equiv.Perm {v // ∃! w, D.Adj v w} := ⟨⟨fun φ => Equiv.Perm.subtypePerm φ.toEquiv (leaf φ), rfl⟩, fun _ _ => rfl⟩
  rw [← Nat.card_perm]
  exact Subgroup.card_dvd_of_injective f ((injective_iff_map_eq_one f).2 fun φ e => RelIso.ext
    (fix t φ fun v h => congrArg Subtype.val (Equiv.congr_fun e ⟨v, h⟩)))

theorem row [Fintype V] (v : V) (c : ℝ) : ∑ w, (if D.Adj v w then c else 0) = D.degree v * c := by
  rw [← sum_filter, sum_const, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree, nsmul_eq_mul]
end GeneralLinearForms.Unique.TreeP

namespace GeneralLinearForms.Unique
open TreeP
theorem s_tree : St_tree := by
  intro l D c h
  have E : ∑ v, (D.degree v : ℝ) = 2 * Nat.card D.edgeSet := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]; exact_mod_cast D.sum_degrees_eq_twice_card_edges
  have C := c.card_vert_le_card_edgeSet_add_one
  have h1 := h 1 fun _ => one_pos
  simp only [Pi.one_apply, row, mul_one, E, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h1' : Nat.card D.edgeSet < l := by exact_mod_cast (show (Nat.card D.edgeSet : ℝ) < l by linarith)
  rw [Nat.card_fin] at C
  refine (dvd (isTree_iff_connected_and_card.2 ⟨c, by rw [Nat.card_fin]; omega⟩)).trans (Nat.factorial_dvd_factorial (n := 3) ?_)
  let y (v : Fin l) : ℝ := if ∃! w, D.Adj v w then 1 else 0
  have Y : ∑ v, y v = Nat.card {v // ∃! w, D.Adj v w} := by simp [y, Fintype.card_subtype]
  have yd (v) : D.degree v * y v = y v := by
    by_cases q : ∃! w, D.Adj v w
    · rw [degree_eq_one_iff_existsUnique_adj.2 q, Nat.cast_one, one_mul]
    · simp [y, q]
  have y0 (v) : 0 ≤ y v ∧ y v ≤ 1 ∧ (2 - y v) ^ 2 = 4 - 3 * y v := by
    simp only [y]; split_ifs <;> norm_num
  have h2 := h (fun v => 2 - y v) fun v => by linarith [y0 v]
  have S : ∑ i, ∑ k, ((if D.Adj i k then 4 else 0) - 2 * (if D.Adj i k then y i else 0) - 2 * (if D.Adj k i then y k else 0)) ≤
      ∑ i, ∑ k, if D.Adj i k then (2 - y i) * (2 - y k) else 0 := sum_le_sum fun i _ => sum_le_sum fun k _ => by
    simp only [D.adj_comm k i]
    split_ifs
    · nlinarith [mul_nonneg (y0 i).1 (y0 k).1]
    · simp
  simp only [sum_sub_distrib, ← mul_sum] at S
  rw [sum_comm (f := fun i k => if D.Adj k i then y k else 0)] at S
  simp only [row, yd, ← sum_mul, E, Y] at S
  simp only [fun v => (y0 v).2.2, sum_sub_distrib, ← mul_sum, Y, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have C' : (l : ℝ) ≤ Nat.card D.edgeSet + 1 := by exact_mod_cast C
  exact Nat.le_of_lt_succ (by exact_mod_cast (show (Nat.card {v // ∃! w, D.Adj v w} : ℝ) < 4 by linarith))
end GeneralLinearForms.Unique
