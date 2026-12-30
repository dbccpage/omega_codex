import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Implications

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.MemberSystemsProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets

theorem main : SatakeUniqueness.MemberSystemsClaim := by
  intro F _ _ S W γ h
  choose b hb _ using h
  exact ⟨fun j v => if hv : v ∉ S then b v hv j else 0, fun j v hv => by
    simp only [hv, not_false_eq_true, dif_pos]
    exact hb v hv j⟩

end GeneralLinearForms.Proofs₂.MemberSystemsProof
