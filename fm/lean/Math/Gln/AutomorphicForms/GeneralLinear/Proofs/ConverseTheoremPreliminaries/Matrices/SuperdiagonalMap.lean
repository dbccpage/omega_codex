import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.Families
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.AdditiveCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSuperdiagonal
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section wh
variable {K : Type} [NormedField K] {n : ℕ}

end wh

theorem sup_map {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S) (p : ℕ) (y : GL (Fin n) R) :
    sup p (GeneralLinearGroup.map f y) = f (sup p y) := by
  unfold sup
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rfl
  · exact (map_zero f).symm
