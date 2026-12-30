import Gln.AutomorphicForms.GeneralLinear.Proofs.PrimeOrderCharacters.DirichletReduction

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimeOrderDirichletCharacters

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.NumberFieldPlaces.St_up → GeneralLinearForms.PrimeOrderCharacters.St_dirCyc → GeneralLinearForms.PrimeOrderCharacters.St_dirKer → GeneralLinearForms.PrimeOrderCharacters.St_dir :=
  fun h1 h2 h3 h4 => core h1 h2 h3 h4

end GeneralLinearForms.Proofs₂.PrimeOrderDirichletCharacters
