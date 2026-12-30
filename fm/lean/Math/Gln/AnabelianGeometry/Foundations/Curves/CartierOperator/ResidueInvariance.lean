import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.IteratedResidue

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem cartierResidueClause_holds : CartierResidueClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := functionField_charP C p
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  obtain ⟨hA, hB, hC3, -⟩ := hD
  intro V h
  have hex : ∃ τ : C.F, B.IsUnif V τ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  have hun : B.IsUnif V (un C V) := by
    unfold un; rw [dif_pos hex]; exact Classical.choose_spec hex
  have hdun := derivation_uniformizer_ne_zero Δ p hF hA hun
  have hrs : ∀ g : C.F, Δ.rs V g = C.cf V (un C V) 1 (g / Δ.dr (un C V)) := fun g => rfl
  refine ⟨by rw [hrs, hrs]; exact residue_cartier_pow_eq_residue p hA hB hc hun hdun h, fun τ hτ => ?_⟩
  have hdτ := derivation_uniformizer_ne_zero Δ p hF hA hτ
  have hdisc := exists_valuation_eq_unif_zpow₂ hF hun
  obtain ⟨n, hn⟩ : ∃ n : ℕ, V.1.valuation (h / Δ.dr (un C V)) ≤ V.1.valuation (un C V) ^ (-(n : ℤ)) := by
    by_cases h0 : h / Δ.dr (un C V) = 0
    · exact ⟨0, by rw [h0, map_zero]; exact zero_le⟩
    obtain ⟨m, hm⟩ := hdisc _ h0
    refine ⟨(-m).toNat, ?_⟩
    rw [hm, zpow_le_zpow_iff_right_of_lt_one₀ (valuation_unif_pos hun) hun.1]
    omega
  obtain ⟨e, he⟩ := exists_iterate_cartier_simple_pole p hA hB hun hdun hdisc n h hn
  rw [hrs, residue_eq_residue_iterate_cartier_pow p hA hB hc hun hdun e h, residue_eq_residue_iterate_cartier_pow p hA hB hc hτ hdτ e h,
    residue_indep_unif_of_simple_pole hc hC3 hun hτ hdun hdτ he]

end PadicSections.G.Mv
