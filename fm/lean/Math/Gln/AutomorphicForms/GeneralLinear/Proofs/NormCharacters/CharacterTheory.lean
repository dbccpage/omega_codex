import Gln.AutomorphicForms.GeneralLinear.Group01.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.NormCharacterTheory
open GeneralLinearForms.SatakeSystemBackground

theorem main : Rq.St_leg → Rq.St_dir → NumberFieldPlaces.St_chrT := fun a b F _ _ =>
  ⟨fun α S h => a F α S fun v => mt (h v), fun m χ S m0 h => b F m χ S m0 fun v => mt (h v)⟩

end GeneralLinearForms.Proofs₂.NormCharacterTheory
