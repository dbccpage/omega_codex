import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Existence
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
namespace ArtinAllFields.EF.MC
open ArtinSoluble.L.Op (Witt)
variable (p : ℕ) [Fact p.Prime] (W : Type) [CommRing W]

class OverWitt : Prop where
  out : ∃ f : Witt p →+* W, f.Finite

instance OverWitt.of_finite [Algebra (Witt p) W] [h : Module.Finite (Witt p) W] : OverWitt p W := ⟨_, RingHom.finite_algebraMap.2 h⟩

instance OverWitt.of_fits [ArtinSoluble.CA.IsCNL W] [Algebra (Witt p) W] [Ints p W] [Fits p W] : OverWitt p W := by
  obtain ⟨_, _, _⟩ := exists_wittExtensionIntegers_witt p
  exact ⟨algebraMap _ _, Ints.finite (p := p) (RingHom.ext fun w => (Fits.e_witt (O := W) w).trans (Fits.e_witt (O := Witt p) w).symm)⟩

end ArtinAllFields.EF.MC
