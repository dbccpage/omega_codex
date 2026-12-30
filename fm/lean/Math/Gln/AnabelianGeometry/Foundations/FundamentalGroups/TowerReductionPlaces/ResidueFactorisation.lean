import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.TrivialValuationRing

noncomputable section
namespace PadicSections
namespace G

theorem isLocalHom_of_eq_zero_iff_lt_one {X T : Type} [Field X] [Field T] (B : ValuationSubring X) (r : B →+* T)
    (hk : ∀ b : B, r b = 0 ↔ B.valuation (b : X) < 1) : IsLocalHom r := by
  constructor
  intro b hb
  by_contra h
  have hm : b ∈ IsLocalRing.maximalIdeal B :=
    (IsLocalRing.mem_maximalIdeal b).2 (mem_nonunits_iff.2 h)
  have h0 : r b = 0 := (hk b).2 ((ValuationSubring.valuation_lt_one_iff B b).1 hm)
  exact hb.ne_zero h0

theorem exists_residueField_hom_factor {X T : Type} [Field X] [Field T] (B : ValuationSubring X) (r : B →+* T)
    (hk : ∀ b : B, r b = 0 ↔ B.valuation (b : X) < 1) :
    ∃ rb : IsLocalRing.ResidueField B →+* T, ∀ b : B, rb (IsLocalRing.residue B b) = r b := by
  have := isLocalHom_of_eq_zero_iff_lt_one B r hk
  exact ⟨IsLocalRing.ResidueField.lift r, fun b => IsLocalRing.ResidueField.lift_residue_apply r b⟩

theorem comap_ne_top_of_isIntegral {L E : Type} [Field L] [Field E] [Algebra L E] [Algebra.IsIntegral L E]
    (W : ValuationSubring E) (hW : W ≠ ⊤) : W.comap (algebraMap L E) ≠ ⊤ :=
  fun h => hW (top_of_comap W h)

end G
end PadicSections
