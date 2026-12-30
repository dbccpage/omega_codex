import Gln.AnabelianGeometry.Foundations.Curves.Divisors.EffectiveDivisorPoints

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_points_nsmul_class_eq (hF : B.IsFunField ka K) {g : ℕ} (hg : B.IsGenus ka K (g : ℤ))
    (hdeg : ∀ V : B.HPlace ka K, V.deg = 1)
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D)
    (n : ℕ) (x0 : B.HPlace ka K) (v : Fin g → B.HPlace ka K) :
    ∃ u : Fin g → B.HPlace ka K,
      n • ((∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ)) -
        ((∑ i, Finsupp.single (u i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ)) ∈ B.Prin ka K := by
  have hsd : ∀ s : Finset (Fin g),
      B.HDiv.deg (∑ i ∈ s, Finsupp.single (v i) (1 : ℤ) : B.HDiv ka K) = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [deg_eq_sum_of_forall_deg_eq_one hdeg]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, deg_add_of_forall_deg_eq_one hdeg, deg_single_of_forall_deg_eq_one₂ hdeg, ih,
        Finset.card_insert_of_notMem ha]
      push_cast; ring
  set D : B.HDiv ka K := n • ((∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ)) +
    Finsupp.single x0 (g : ℤ) with hD
  have hdD : D.deg = g := by
    rw [hD, deg_add_of_forall_deg_eq_one hdeg, deg_single_of_forall_deg_eq_one₂ hdeg]
    have h00 : B.HDiv.deg (0 : B.HDiv ka K) = 0 := by
      rw [deg_eq_sum_of_forall_deg_eq_one hdeg]; exact Finsupp.sum_zero_index
    have hneg : ∀ X : B.HDiv ka K, B.HDiv.deg (-X) = -B.HDiv.deg X := fun X => by
      have := deg_add_of_forall_deg_eq_one hdeg X (-X)
      rw [add_neg_cancel, h00] at this
      linarith
    have hsm : ∀ (c : ℕ) (X : B.HDiv ka K), B.HDiv.deg (c • X) = c * B.HDiv.deg X := by
      intro c X
      induction c with
      | zero => rw [zero_smul, h00]; simp
      | succ c ih => rw [succ_nsmul, deg_add_of_forall_deg_eq_one hdeg, ih]; push_cast; ring
    have h1 : B.HDiv.deg (n • ((∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ)) :
        B.HDiv ka K) = n * (B.HDiv.deg (∑ i, Finsupp.single (v i) (1 : ℤ) : B.HDiv ka K) - g) := by
      rw [hsm, sub_eq_add_neg, deg_add_of_forall_deg_eq_one hdeg, hneg, deg_single_of_forall_deg_eq_one₂ hdeg]
      ring
    rw [h1, hsd, Finset.card_univ, Fintype.card_fin]
    ring
  obtain ⟨E, hE0, hdE, hDE⟩ := exists_effective_linearly_equivalent_of_genus_le hF hg hdeg hu hd D (by rw [hdD])
  rw [hdD] at hdE
  obtain ⟨u, hu'⟩ := exists_eq_sum_single_of_effective hdeg g E hE0 hdE
  refine ⟨u, ?_⟩
  rw [← hu']
  have e : n • ((∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ)) -
      (E - Finsupp.single x0 (g : ℤ)) = D - E := by rw [hD]; abel
  rw [e]
  exact hDE

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
