import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.ChordParameter
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

section Sb
variable {l : ℕ} [Fact l.Prime] {la : ℂ_[l]}

theorem exists_co_two_torsion_padicComplex (h2 : ‖(2 : ℂ_[l])‖ = 1) (hla1 : ‖la‖ = 1) (hla2 : ‖la - 1‖ = 1) (e₀ : ℂ_[l])
    (he : e₀ = 0 ∨ e₀ = 1 ∨ e₀ = la) : ∃ T : Pt la, HasAffineCoordinates₂ T e₀ 0 := by
  have h2ne : (2 : ℂ_[l]) ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
  have hla0 : la ≠ 0 := fun h => by rw [h, norm_zero] at hla1; exact zero_ne_one hla1
  have hla1' : la ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hla2; exact zero_ne_one hla2
  exact ⟨Point.some e₀ 0 (legendre_nonsingular_of_equation₂ h2ne hla0 hla1' (by rcases he with h | h | h <;> subst h <;> ring)), ⟨_, rfl⟩⟩

theorem one_lt_norm_x_of_mem_nearOriginSubgroup₃ (hD : ∀ δ < (1 : ℝ), ∀ (p p' : Pt la) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup la δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ))
    (h2 : ‖(2 : ℂ_[l])‖ = 1) (hla1 : ‖la‖ = 1) (hla2 : ‖la - 1‖ = 1) {δ : ℝ} (hδ : δ < 1) {D : Pt la} {x y : ℂ_[l]}
    (hDe : D ∈ NearOriginSubgroup la δ) (hC : HasAffineCoordinates₂ D x y) : 1 < ‖x‖ := by
  have hla1' : la ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hla2; exact zero_ne_one hla2
  have hδ' : max δ 0 < 1 := max_lt hδ zero_lt_one
  have hDe' : D ∈ NearOriginSubgroup la (max δ 0) := nearOriginSubgroup_mono₂ _ (le_max_left _ _) hDe
  by_contra hx
  push Not at hx
  have hneg := coords_neg₂ hC
  have h2D : D - (-D) ∈ NearOriginSubgroup la (max δ 0) := by rw [sub_neg_eq_add]; exact add_mem hDe' hDe'
  have hy := ((hD (max δ 0) hδ' D (-D) x y x (-y) hC hneg hx (le_max_right _ _)).1 h2D).2
  rw [show y - -y = 2 * y by ring, norm_mul, h2, one_mul] at hy
  have e := legendre_equation_of_coords₂ hC
  have hprod : ‖x‖ * ‖x - 1‖ * ‖x - la‖ < 1 := by
    rw [← norm_mul, ← norm_mul, ← e, norm_pow]
    have hy1 : ‖y‖ < 1 := lt_of_le_of_lt hy hδ'
    nlinarith [norm_nonneg y]
  have hx1 : ‖x - 1‖ ≤ 1 := by rw [sub_eq_add_neg]; exact padicComplex_norm_add_le₂ hx (by rw [norm_neg, norm_one])
  obtain ⟨e₀, he₀, hxe⟩ : ∃ e₀ : ℂ_[l], (e₀ = 0 ∨ e₀ = 1 ∨ e₀ = la) ∧ ‖x - e₀‖ < 1 := by
    by_cases h0 : ‖x‖ < 1
    · exact ⟨0, Or.inl rfl, by rwa [sub_zero]⟩
    by_cases h1 : ‖x - 1‖ < 1
    · exact ⟨1, Or.inr (Or.inl rfl), h1⟩
    have e1 : ‖x‖ = 1 := le_antisymm hx (not_lt.1 h0)
    have e2 : ‖x - 1‖ = 1 := le_antisymm hx1 (not_lt.1 h1)
    refine ⟨la, Or.inr (Or.inr rfl), ?_⟩
    rw [e1, e2, one_mul, one_mul] at hprod
    exact hprod
  obtain ⟨T, hT⟩ := exists_co_two_torsion_padicComplex h2 hla1 hla2 e₀ he₀
  have hδ2 : max ‖x - e₀‖ ‖y‖ < 1 := max_lt hxe (lt_of_le_of_lt hy hδ')
  have hDT : D - T ∈ NearOriginSubgroup la (max ‖x - e₀‖ ‖y‖) :=
    (hD _ hδ2 D T x y e₀ 0 hC hT hx (le_max_of_le_left (norm_nonneg _))).2 ⟨le_max_left _ _, by rw [sub_zero]; exact le_max_right _ _⟩
  have hTm : T ∈ NearOriginSubgroup la (max (max δ 0) (max ‖x - e₀‖ ‖y‖)) := by
    have h3 := sub_mem (nearOriginSubgroup_mono₂ _ (le_max_left _ _) hDe') (nearOriginSubgroup_mono₂ _ (le_max_right _ _) hDT)
    rwa [sub_sub_cancel] at h3
  have hm1 : max (max δ 0) (max ‖x - e₀‖ ‖y‖) < 1 := max_lt hδ' hδ2
  have hm0 : 0 ≤ max (max δ 0) (max ‖x - e₀‖ ‖y‖) := le_max_of_le_left (le_max_right _ _)
  obtain ⟨P0, hP0⟩ := exists_co_two_torsion_padicComplex h2 hla1 hla2 0 (Or.inl rfl)
  obtain ⟨P1, hP1⟩ := exists_co_two_torsion_padicComplex h2 hla1 hla2 1 (Or.inr (Or.inl rfl))
  obtain ⟨Pl, hPl⟩ := exists_co_two_torsion_padicComplex h2 hla1 hla2 la (Or.inr (Or.inr rfl))
  rcases he₀ with h | h | h
  · subst h
    exact two_torsion_not_mem_nearOriginSubgroup₂ hD hla1' hla1.le hla2 hPl hP1 (coords_congr hT (by ring) rfl) hm1 hm0 hTm
  · subst h
    exact two_torsion_not_mem_nearOriginSubgroup₂ hD (e₁ := la) (e₂ := 0) (fun h => by rw [h, norm_zero] at hla1; exact zero_ne_one hla1)
      hla1.le (by rw [sub_zero]; exact hla1) hPl hP0 (coords_congr hT (by ring) rfl) hm1 hm0 hTm
  · subst h
    exact two_torsion_not_mem_nearOriginSubgroup₂ hD (e₁ := 1) (e₂ := 0) one_ne_zero (by rw [norm_one]) (by rw [sub_zero, norm_one]) hP1 hP0
      (coords_congr hT (by ring) rfl) hm1 hm0 hTm
end Sb

end PadicSections.G.LocalCurveModels
