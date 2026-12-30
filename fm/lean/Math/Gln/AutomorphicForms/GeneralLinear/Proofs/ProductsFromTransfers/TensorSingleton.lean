import Gln.AutomorphicForms.GeneralLinear.Proofs.WeakTransferTowers.ResidueCardinality
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.SolubleExtensions
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.TensorSingleton
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GodementJacquet GeneralLinearForms.WeakTransferTowers GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.Proofs₂.WeakTransferResidueCardinality

theorem ten_singleton_eq_map_mul (a : Multiset ℂ) (c : ℂ) : ten a {c} = a.map (· * c) := by
  unfold ten; simp only [Multiset.map_singleton]
  exact Multiset.bind_singleton a _

end GeneralLinearForms.Proofs₂.TensorSingleton
