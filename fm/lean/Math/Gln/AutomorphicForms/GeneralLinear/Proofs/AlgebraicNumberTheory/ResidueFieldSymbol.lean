import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Finset RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ResidueFieldLegendreSymbol
open GeneralLinearForms.SatakeSystemBackground

def residueLegendreSymbol {k : Type} [Field k] [NumberField k] (v : Pl k) (y : 𝓞 k ⧸ v.asIdeal) : ℂ :=
  if y = 0 then 0 else if ∃ x, x ^ 2 = y then 1 else -1

theorem leg_eq {k : Type} [Field k] [NumberField k] (v : Pl k) (α : 𝓞 k) :
    leg α v = residueLegendreSymbol v (Ideal.Quotient.mk v.asIdeal α) := by
  have h : (∃ x : 𝓞 k, x ^ 2 - α ∈ v.asIdeal) ↔ ∃ y, y ^ 2 = Ideal.Quotient.mk v.asIdeal α := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨Ideal.Quotient.mk _ x, by rw [← map_pow, Ideal.Quotient.eq.2 hx]⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨x, Ideal.Quotient.eq.1 (by rw [map_pow, hy])⟩
  simp only [leg, residueLegendreSymbol, Ideal.Quotient.eq_zero_iff_mem, h]

end GeneralLinearForms.Proofs₂.ResidueFieldLegendreSymbol
