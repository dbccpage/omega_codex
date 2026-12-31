import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.OneFormCoordinates.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Derivations

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.OneFormCoordinates

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem derivation_div_mul_symm_of_rank_one {HH : Type} [Field HH] {d : ℕ} (D : Fin (d + 1) → Derivation ℤ HH HH)
    (E : Fin (d + 1) → Fin (d + 1) → HH) (ρ : HH) (y : Fin (d + 1) → HH) (hρ : ρ ≠ 0)
    (hE : ∀ j k, E j k = ρ * y j * y k) (hcl : ∀ j k l, D l (E j k) = D k (E j l))
    (j k l n : Fin (d + 1)) (hn : y n ≠ 0) :
    D l (y j / y n) * y k = D k (y j / y n) * y l := by
  have hF : ∀ k, E n k = ρ * y n * y k := fun k => hE n k
  have hEj : ∀ k, E j k = (y j / y n) * E n k := by
    intro k
    rw [hE, hE]
    field_simp
  have hB := hcl j k l
  rw [hEj k, hEj l, Derivation.leibniz, Derivation.leibniz, hcl n k l] at hB
  simp only [smul_eq_mul] at hB
  have h2 : E n k * D l (y j / y n) = E n l * D k (y j / y n) := by
    linear_combination hB
  rw [hF, hF] at h2
  have hρn : ρ * y n ≠ 0 := mul_ne_zero hρ hn
  apply mul_left_cancel₀ hρn
  linear_combination h2

theorem closedFormRankOneTheorem_thm : closedFormRankOneTheorem := by
  intro HH _ d D θ E hθ hh
  obtain ⟨hcl, hsum, hrk, hne⟩ := hh
  have hd : ∀ k l, ∑ j, θ j * D l (E j k) + E l k = 0 := by
    intro k l
    have h := congrArg (D l) (hsum k)
    rw [map_sum, map_zero] at h
    rw [← h]
    simp only [Derivation.leibniz, smul_eq_mul, hθ, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hsym : ∀ k l, E l k = E k l := by
    intro k l
    have h1 := hd k l
    have h2 := hd l k
    have hs : ∑ j, θ j * D l (E j k) = ∑ j, θ j * D k (E j l) :=
      Finset.sum_congr rfl (fun j _ => by rw [hcl j k l])
    rw [hs] at h1
    linear_combination h1 - h2
  obtain ⟨n, k0, h0⟩ := hne
  have hnn : E n n ≠ 0 := by
    have h := hrk n k0 n k0
    rw [hsym n k0] at h
    intro hz
    rw [hz, zero_mul] at h
    exact h0 (pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by rw [sq]; exact h.symm))
  have hE : ∀ j k, E j k = (E n n)⁻¹ * E j n * E k n := by
    intro j k
    have h := hrk j n k n
    rw [hsym k n] at h
    field_simp
    linear_combination h
  refine ⟨(E n n)⁻¹, fun j => E j n, inv_ne_zero hnn, hE, ?_, hsum n, hcl, ?_⟩
  · intro hz
    exact hnn (congrFun hz n)
  · intro j k l m hm
    exact derivation_div_mul_symm_of_rank_one D E (E n n)⁻¹ (fun j => E j n) (inv_ne_zero hnn) hE hcl j k l m hm

theorem rankOneDataOfClosedForms_thm : rankOneDataOfClosedForms := by
  intro K _ _ d HH _ _ D' I _ m E Γ _ x h1 hB h3 h4 h5
  have hθ : ∀ j k, D' k (extensionVar K d HH j) = if j = k then 1 else 0 := by
    intro j k
    rw [extensionVar, h1, _root_.gaussCompletionPderiv_th]
    split_ifs <;> simp
  have key : ∀ i, ∃ (ρ : HH) (y : Fin (d + 1) → HH),
      (∀ j k, E i j k = 0) ∨ rankOneFormConclusion D' (extensionVar K d HH) (E i) ρ y := by
    intro i
    rcases hB i with h | h
    · exact ⟨0, 0, Or.inl h⟩
    · obtain ⟨ρ, y, hc⟩ := closedFormRankOneTheorem_thm HH d D' _ (E i) hθ h
      exact ⟨ρ, y, Or.inr hc⟩
  choose ρ yv hρ using key
  exact ⟨yv, ρ, h1, hρ, h3, h4, h5⟩

end AbsoluteGrothendieck.GaussFields.OneFormCoordinates
