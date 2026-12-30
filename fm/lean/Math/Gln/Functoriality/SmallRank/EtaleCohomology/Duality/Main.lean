import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Main
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.TotalComplexUnit
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1]
theorem mainF6 : OpenPushforwardConstructible Λ l := openPushforwardConstructible_of_tensorDataExists Λ l (tensorDataExists_holds Λ)
theorem strictLocal_shriek_vanishing : StrictLocalShriekVanishing Λ l := strictLocalShriekVanishing_of_tensorDataExists Λ l (tensorDataExists_holds Λ)
theorem mainV4 : ProjectiveCorrespondenceStatement Λ l := weakLefschetzCorrespondences_of_tensorDataExists Λ l (tensorDataExists_holds Λ)
end EtaleDuality
