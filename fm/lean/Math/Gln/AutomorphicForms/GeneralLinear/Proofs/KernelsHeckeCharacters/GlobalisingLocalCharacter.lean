import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.LocalCharacterExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterKernelLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.KernelsHeckeCharacters

theorem main : ArchimedeanCharacterCancelsOnUnits → LocalCharacterExtendsOfCancellation → IwahoriForms.FiniteOrderCharacterGlobalises := by
  intro hL hi k _ _ _ v ξ N t hN hξ ht h1
  obtain ⟨T, L, hvT, hT⟩ := hL k v ξ N hN hξ
  exact hi k v ξ N t T L hN hξ ht h1 hvT hT

end GeneralLinearForms.Proofs₂.HeckeCharacterKernelLemma
