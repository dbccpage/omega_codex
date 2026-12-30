import Gln.Functoriality.SmallRank.PadicGroups.Exponents.GeneralLinear
namespace SymplecticTransfer
theorem t5ExpGL : SymplecticTransfer.T5ExpGL := fun _ _ _ _ _ _ _ _ _ _ _ h5 b _ _ => G2.exponentsGL_of_primitiveLocalInputs h5 b.2.2.1
theorem t5ExpG : SymplecticTransfer.T5ExpG := fun _ _ _ _ _ _ _ _ _ _ _ h5 hm _ _ h => G2.exponentsSp_of_subInduced h5 hm h
end SymplecticTransfer
