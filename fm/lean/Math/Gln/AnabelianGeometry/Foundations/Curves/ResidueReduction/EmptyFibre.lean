import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.FibreStatement
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ResidueEmptyFibre

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ResidueReductionFibre

theorem emptyFibre_of_premises (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) : Emp := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ s u rd rp hs hR y hne φ
  obtain ⟨-, -, -, hfix, -, -, -, hV, -⟩ := hR
  have hreg : ∀ f : u, rd f ∈ y.1 := fun f =>
    (hV f y fun x hx => absurd hx (hne x)).1
  obtain ⟨t, -, -, htu⟩ := (gn_holds₃ p K k Ω hp hU C hC).1 y
  set τ := t - algebraMap Ω C.F (C.vl y t)
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC y τ htu
  have hmem : ∀ f : C.F, f ∈ y.1 ↔ ∀ j, 0 < j → C.cf y τ j f = 0 := by
    intro f
    rw [← (hcf.2.2.1 f 0), neg_zero, zpow_zero, ValuationSubring.valuation_le_one_iff]
  have ht0 : Δ.t₀ ∈ y.1 := by
    have hK : Δ.t₀ ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
      unfold Cv.FunctionSubfieldOver; exact Subfield.subset_closure (Or.inl Δ.h₀)
    obtain ⟨h, hh⟩ := hfix _ hK
    have := hreg ⟨_, h⟩
    rwa [hh] at this
  have hrel := (hDe2 p K k Ω hp hU C hC Δ).2.2.1 y τ
  have hinv : (Δ.dr τ)⁻¹ ∈ y.1 := by
    rw [hmem]
    intro m hm
    have h1 := hrel (m - 1) Δ.t₀ htu
    rw [Δ.h₁, one_div, sub_add_cancel] at h1
    rw [h1]
    by_cases hm1 : m = 1
    · subst hm1; simp
    · rw [(hmem Δ.t₀).1 ht0 (m - 1) (by omega), mul_zero]
  have hg : rd φ / Δ.dr τ ∈ y.1 := by
    rw [div_eq_mul_inv]; exact y.1.mul_mem _ _ (hreg φ) hinv
  rw [((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 y (rd φ)).2 τ htu]
  exact (hmem _).1 hg 1 one_pos

end PadicSections.G.ResidueEmptyFibre
