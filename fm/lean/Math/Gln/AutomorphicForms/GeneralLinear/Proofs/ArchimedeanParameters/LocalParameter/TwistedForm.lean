import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CMComparison

open NumberField RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.TwistedFormLocalParameter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanParameters

theorem main : TwistsAndConjugates.St_tw → TwistedFormSatakeParameters := by
  intro h k _ _ f χ hχ
  by_cases hx : ∃ v a z, Sat v f.φ a ∧ Sat v χ.φ {z}
  · obtain ⟨g, hg⟩ := h k f χ hχ
    obtain ⟨v, a, z, h1, h2⟩ := hx
    refine ⟨g, ?_, fun v a e => hg v a e⟩
    have := (hg v a z h1 h2).1
    rw [Multiset.card_map] at this
    exact this.symm.trans h1.1
  · exact ⟨f, rfl, fun v a e h1 h2 => absurd ⟨v, a, e, h1, h2⟩ hx⟩

end GeneralLinearForms.Proofs₂.TwistedFormLocalParameter
