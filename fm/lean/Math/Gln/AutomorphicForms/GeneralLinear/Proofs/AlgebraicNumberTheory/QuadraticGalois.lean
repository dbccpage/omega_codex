import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.TowerIntegers

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.TowerIntegers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.NumberFieldPlaces

section sp
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']

end sp

section tower
variable {F K2 K4 : Type} [Field F] [NumberField F] [Field K2] [NumberField K2] [Field K4] [NumberField K4]
  [Algebra F K2] [Algebra K2 K4] [Algebra F K4] [IsScalarTower F K2 K4]

variable [IsGalois F K4]

theorem isGalois_of_finrank_eq_two (r2 : Module.finrank F K2 = 2) : IsGalois F K2 := by
  have : Algebra.IsQuadraticExtension F K2 := { finrank_eq_two' := r2 }
  infer_instance

variable [IsGalois F K2]

end tower

end GeneralLinearForms.Proofs₂.TowerIntegers
