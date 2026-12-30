import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.ClassicalMaassForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms

def IsSphericalEigenformWithParameters (l : Multiset ℂ) (f : Form ℚ) (S : Finset (Pl ℚ)) (a : Pl ℚ → Multiset ℂ) : Prop := LevelPlaces S ∧ Par f S a ∧ Eigen f ∧ ∀ τ, FixedBySpecialOrthogonalAt τ f ∧ HasInfinitesimalCharacter τ f.φ l
def Got (n : ℕ) (l : Multiset ℂ) : Prop := l.sum = 0 ∧ l.card = n ∧ ∃ f S a, f.n = n ∧ IsSphericalEigenformWithParameters l f S a

def MaassFormGivesAdelicEigenform : Prop := ∀ (n N : ℕ) l (φ : GL (Fin n) ℝ → ℂ), MaassFn N l φ → Got n l
def SphericalImpliesMaassJacquetShalika : Prop := LastSph → ClassicalForms.MaassJacquetShalikaBound

end GeneralLinearForms.ClassicalMaassForms
