import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromEtaleCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
namespace AutomorphicTensorProduct
theorem etCoh : EtCoh := fun l _ => ⟨EtaleCohomologyTheory.W l, EtaleCohomologyTheory.weilCoh l, EtaleCohomologyTheory.etIn l⟩
theorem selberg_and_ramanujan_maass : (MaassForm.Selberg ∧ MaassForm.Ramanujan) ∧ MaassForm.SelbergMod ∧ MaassForm.RamanujanMod := fromEt etCoh
theorem tensor : T1 := t1FromEt etCoh
theorem coreAll : Core := coreFromCoh (hasCoh etCoh)
end AutomorphicTensorProduct
