import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.MovedIntegralElement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.InfiniteResidueField

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem norm_sub_le_max_norm₂ (a b : CC) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem exists_integral_lt_norm_map_sub {L0 : Subfield CC} {x0 : CC} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : (p : ℝ) ^ 2 * ε ≤ (p : ℝ)⁻¹) (f : Polynomial CC) (hf0 : f ≠ 0)
    (hfc : ∀ n, f.coeff n ∈ L0) (hfx : f.eval x0 = 0) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    (hd : closure {s : CC | isAlgebraicOverSubfield L0 s} = Set.univ) (σ : CC ≃+* CC)
    (hσn : ∀ c, ‖σ c‖ = ‖c‖) (hσ0 : ∀ a ∈ L0, σ a = a) (hne : σ x0 ≠ x0) :
    ∃ a ∈ Subfield.closure ((L0 : Set CC) ∪ {x0}), ‖a‖ ≤ 1 ∧ ε < ‖σ a - a‖ := by
  by_contra hcon
  push Not at hcon
  refine hne (fixes_generator_of_mem_nearIdentityAuts hε0 hε f hf0 hfc hfx hp hd σ ⟨hσn, hσ0, fun a ha ha1 => ?_⟩)
  by_contra hlt
  push Not at hlt
  have hδ : 0 < ‖σ a - a‖ := lt_of_le_of_lt hε0 hlt
  have ha' : a ∈ closure (Subfield.closure ((L0 : Set CC) ∪ {x0}) : Set CC) := ha
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 ha' (min 1 ‖σ a - a‖) (lt_min one_pos hδ)
  rw [dist_eq_norm] at hab
  have hab1 : ‖a - b‖ < 1 := lt_of_lt_of_le hab (min_le_left _ _)
  have hab2 : ‖a - b‖ < ‖σ a - a‖ := lt_of_lt_of_le hab (min_le_right _ _)
  have hb1 : ‖b‖ ≤ 1 := by
    have e : b = a - (a - b) := by ring
    rw [e]
    exact (norm_sub_le_max_norm₂ _ _).trans (max_le ha1 hab1.le)
  have hsb := hcon b hb hb1
  have heq : σ a - a = σ (a - b) + (σ b - b) - (a - b) := by rw [map_sub]; ring
  have hlt2 : ‖σ a - a‖ < ‖σ a - a‖ := by
    calc ‖σ a - a‖ = ‖σ (a - b) + (σ b - b) - (a - b)‖ := by rw [← heq]
      _ ≤ max ‖σ (a - b) + (σ b - b)‖ ‖a - b‖ := norm_sub_le_max_norm₂ _ _
      _ < ‖σ a - a‖ := by
        refine max_lt (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)) hab2
        · rw [hσn]; exact hab2
        · exact lt_of_le_of_lt hsb hlt
  exact lt_irrefl _ hlt2

theorem exists_integral_le_norm_add_mul (C : Subfield CC) [IsAlgClosed C] {ι : Type} [Fintype ι] (u v : ι → CC)
    (r : ℝ) (h : ∀ i, r ≤ ‖u i‖ ∨ r < ‖v i‖) :
    ∃ c ∈ C, ‖c‖ ≤ 1 ∧ ∀ i, r ≤ ‖u i + c * v i‖ := by
  have hclose : ∀ i (c c' : CC), ‖c‖ ≤ 1 → ‖u i + c * v i‖ < r → ‖u i + c' * v i‖ < r →
      ‖c - c'‖ < 1 := by
    intro i c c' hc h1 h2
    by_contra hge
    push Not at hge
    have hv : ‖v i‖ < r := by
      have e1 : (c - c') * v i = (u i + c * v i) - (u i + c' * v i) := by ring
      have h3 : ‖(c - c') * v i‖ < r := by
        rw [e1]
        exact lt_of_le_of_lt (norm_sub_le_max_norm₂ _ _) (max_lt h1 h2)
      rw [norm_mul] at h3
      calc ‖v i‖ = 1 * ‖v i‖ := (one_mul _).symm
        _ ≤ ‖c - c'‖ * ‖v i‖ := by gcongr
        _ < r := h3
    rcases h i with hu | hv'
    · have hcv : ‖c * v i‖ < ‖u i‖ := by
        rw [norm_mul]
        calc ‖c‖ * ‖v i‖ ≤ 1 * ‖v i‖ := by gcongr
          _ = ‖v i‖ := one_mul _
          _ < ‖u i‖ := lt_of_lt_of_le hv hu
      have he := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hcv)
      rw [he] at h1
      exact absurd (lt_of_le_of_lt (le_max_left _ _) h1) (not_lt.2 hu)
    · exact absurd hv (not_lt.2 hv'.le)
  have hinf := AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.infinite_quotient_normLtOneIdeal C
  let e : Fin (Fintype.card ι + 1) ↪ (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.normLeOneSubring₂ C ⧸ AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.normLtOneIdeal C) :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let cs : Fin (Fintype.card ι + 1) → AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.normLeOneSubring₂ C :=
    fun k => Function.surjInv Ideal.Quotient.mk_surjective (e k)
  have hcs : ∀ k, Ideal.Quotient.mk (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.normLtOneIdeal C) (cs k) = e k :=
    fun k => Function.surjInv_eq _ _
  have hdist : ∀ k k', k ≠ k' → ‖((cs k : C) : CC) - ((cs k' : C) : CC)‖ = 1 := by
    intro k k' hkk
    have hne : cs k - cs k' ∉ AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.normLtOneIdeal C := by
      intro hm
      apply hkk
      apply e.injective
      rw [← hcs, ← hcs]
      exact Ideal.Quotient.eq.2 hm
    have h1 := AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.norm_of_not_mem C _ hne
    simpa using h1
  by_contra hcon
  push Not at hcon
  have hbad : ∀ k, ∃ i, ‖u i + ((cs k : C) : CC) * v i‖ < r :=
    fun k => hcon _ (cs k : C).2 (cs k).2
  choose φ hφ using hbad
  have hinj : Function.Injective φ := by
    intro k k' hkk
    by_contra hne
    have h2 : ‖u (φ k) + ((cs k' : C) : CC) * v (φ k)‖ < r := by rw [hkk]; exact hφ k'
    have h1 := hclose (φ k) _ _ (cs k).2 (hφ k) h2
    rw [hdist k k' hne] at h1
    exact lt_irrefl _ h1
  have hc := Fintype.card_le_of_injective φ hinj
  simp at hc

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
