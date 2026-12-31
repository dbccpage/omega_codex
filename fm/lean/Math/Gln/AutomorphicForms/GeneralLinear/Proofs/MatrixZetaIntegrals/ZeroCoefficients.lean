import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaZeroCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.MatrixZetaIntegrals

section
variable {k : Type} [Field k] [NumberField k]

theorem zeroCoefficients_self_aux (S : Set (Pl k)) : placesOver₉ k S = S := by
  ext w
  have key : ∀ x : Pl k, x = w → (x ∈ S ↔ w ∈ S) := fun x e => by rw [e]
  refine key _ (HeightOneSpectrum.ext (Ideal.ext fun x => ?_))
  rfl

theorem parUp (f : Form k) (S : Finset (Pl k)) (a : Sys k) (h : Par f S a) : ParUp f S a := by
  intro w hw
  refine h w fun hS => hw ?_
  convert hS using 1
  apply HeightOneSpectrum.ext
  ext x
  simp only [HeightOneSpectrum.under_asIdeal, Ideal.under, Ideal.mem_comap]
  convert Iff.rfl using 2
  symm
  rfl

theorem fourierCoefficient_zero [AdeleTopologyProperties k] {n : ℕ} (c : k) (j : ℕ) : coF c (0 : G k n → ℂ) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => funext g; simp [coF, step, ih, avg]

end

end GeneralLinearForms.Proofs₂.MatrixZetaZeroCoefficients
