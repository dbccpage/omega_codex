import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliIdentity

namespace GeneralLinearForms.Proofs₂.CapelliIdentityMain
open GeneralLinearForms.ArchimedeanModels

theorem main : ColumnDeterminantNormalOrdering → NormalOrderedSumEqDetMulDet → CapelliIdentityColumns := fun h1 h2 R _ n x d hw => (h1 R n x d hw).trans (h2 R n x d hw)

end GeneralLinearForms.Proofs₂.CapelliIdentityMain
