import Gln.AutomorphicForms.GeneralLinear.Proofs.WeakTransferTowers.AlmostAllPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakTransferResidueCardinality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GodementJacquet GeneralLinearForms.WeakTransferTowers

theorem q_pos {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 < q v := by
  have := HeightOneSpectrum.one_lt_absNorm v
  simp only [q]; exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)

end GeneralLinearForms.Proofs₂.WeakTransferResidueCardinality
