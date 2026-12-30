import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IsobaricUniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.Families
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.AdditiveCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerCharacterFactorisation
open GeneralLinearForms.Proofs₂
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

theorem sup_one {R : Type} [CommRing R] {n : ℕ} (p : ℕ) : sup p (1 : GL (Fin n) R) = 0 := by
  unfold sup
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · show (1 : Matrix (Fin n) (Fin n) R) a b = 0
    exact Matrix.one_apply_ne (by intro e; subst e; omega)
  · rfl
