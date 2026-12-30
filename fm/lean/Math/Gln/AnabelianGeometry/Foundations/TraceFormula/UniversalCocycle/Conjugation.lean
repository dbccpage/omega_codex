import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.Subrepresentation

noncomputable section
namespace PadicSections
namespace G
namespace SemidirectIntRepresentation

open PadicSections.G.FiniteLevelTraceDefs PadicSections.G.ConjugationTraceFormula

variable {D : Type} [Group D] [TopologicalSpace D]

lemma universalCocycle_one {l : ℕ} [Fact l.Prime] {U : Subgroup D} [U.Normal] {d : ℕ} {x : Fin d → D}
    {Dc : D → ((D ⧸ U) × Fin d → ℤ_[l])} (hDc : IsUniversalCocycle l U x Dc) : Dc 1 = 0 := by
  have := hDc.1 1 1
  simpa using this

omit [TopologicalSpace D] in
lemma quotientTranslationRep_eq_one_of_mem (R : Type) [CommRing R] (U : Subgroup D) [U.Normal] (d : ℕ) {w : D}
    (hw : w ∈ U) : quotientTranslationRep R U d w = 1 := by
  have : (w : D ⧸ U) = 1 := (QuotientGroup.eq_one_iff w).mpr hw
  ext p c; simp [this]

lemma universalCocycle_conj {l : ℕ} [Fact l.Prime] {U : Subgroup D} [U.Normal] {d : ℕ} {x : Fin d → D}
    {Dc : D → ((D ⧸ U) × Fin d → ℤ_[l])} (hDc : IsUniversalCocycle l U x Dc) (h w : D) (hw : w ∈ U) :
    quotientTranslationRep ℤ_[l] U d h⁻¹ (Dc w) = Dc (h⁻¹ * w * h) := by
  have e3 := hDc.1 h⁻¹ h
  rw [inv_mul_cancel, universalCocycle_one hDc] at e3
  rw [mul_assoc, hDc.1, hDc.1, quotientTranslationRep_eq_one_of_mem ℤ_[l] U d hw, Module.End.one_apply, map_add]
  have : Dc h⁻¹ = -(quotientTranslationRep ℤ_[l] U d h⁻¹ (Dc h)) := eq_neg_of_add_eq_zero_left e3.symm
  rw [this]; abel

end SemidirectIntRepresentation
end G
end PadicSections
