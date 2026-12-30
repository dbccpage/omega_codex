import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.OpenCell.RowVanishing

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorOpenCell
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

theorem main : St_rel → AllLeviEmbeddingProperties → AllWeylElementProperties → St_nn → AllParabolicSubgroupProperties → St_cell := by
  intro hrel _ _ hnn hpp K _ n d g hg h0
  have hr := hrel K n
  have hff : ∀ i : Fin n, fM K i * fM K i = 0 := fun i => (hr.ff i i).2
  have h0' : g.val (ix n ∅) (ix n ∅) ≠ 0 := h0
  let q := g.val (ix n ∅)
  let s : Fin n → K := fun i => if d = true then -q (ix n {i}) / q (ix n ∅) else 0
  let q1 := q ᵥ* (1 - lc (fM K) s * pM K n)
  let y : RadicalRoot d n → K := fun α =>
    if α.1.1 = α.1.2 then s α.1.1 else -q1 (ix n {α.1.1, α.1.2}) / q (ix n ∅)
  have hsh : sh y = s := by
    funext i; simp only [sh, y, s]; split_ifs <;> simp_all
  have hpE : (g * nb y).val (ix n ∅) =
      q1 ᵥ* (Finset.univ.toList.map fun α => 1 + y α • (fM K α.1.1 * fM K α.1.2)).prod := by
    rw [Units.val_mul, ((hnn K n d).nb y).1, hsh, row_mul, ← vecMul_vecMul]
  have hsum : ∀ C : Finset (Fin n), C.card ≤ 2 → (g * nb y).val (ix n ∅) (ix n C) =
      q1 (ix n C) + ∑ α : RadicalRoot d n,
        if C = {α.1.1, α.1.2} ∧ α.1.1 < α.1.2 then y α * q1 (ix n ∅) else 0 := by
    intro C hC
    rw [hpE, entry_mul_list_prod_root_elements hff y _ (Finset.nodup_toList _) q1 C hC, Finset.toList_toFinset]
  have hs : q1 (ix n ∅) = q (ix n ∅) ∧ ∀ m, q1 (ix n {m}) = q (ix n {m}) + s m * q (ix n ∅) :=
    short q s
  have p0 : (g * nb y).val (ix n ∅) (ix n ∅) = q (ix n ∅) := by
    rw [hsum ∅ (by simp), sum_small _ _ _ (by simp), add_zero]; exact hs.1
  have p1 : d = true → ∀ m, (g * nb y).val (ix n ∅) (ix n {m}) = 0 := by
    intro hd m
    rw [hsum {m} (by simp), sum_small _ _ _ (by simp), add_zero, hs.2 m]
    simp only [s, hd, ↓reduceIte]
    rw [div_mul_cancel₀ _ h0']; ring
  have p2 : ∀ C : Finset (Fin n), C.card = 2 → (g * nb y).val (ix n ∅) (ix n C) = 0 := by
    intro C hC
    obtain ⟨a, b, hab, rfl⟩ := pair_of_card C hC
    rw [hsum {a, b} hC.le, sum_pair _ _ hab, hs.1]
    simp only [y, hab.ne, ↓reduceIte]
    rw [div_mul_cancel₀ _ h0']; ring
  have hg' : g * nb y ∈ SpinorNormaliser K n d := mul_mem hg ((hnn K n d).mem y).2
  obtain ⟨a, ha⟩ := (hpp K n d).par _ hg' (key hr _ hg' (by rw [p0]; exact h0') p1 p2)
  refine ⟨a, -y, ?_⟩
  have hinv : (nb y)⁻¹ = nb (-y) := by
    rw [nb, nb, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ((hnn K n d).val y).2, mul_assoc]
  rw [← hinv, ← ha, mul_inv_cancel_right]

end GeneralLinearForms.Proofs₂.SpinorOpenCell
