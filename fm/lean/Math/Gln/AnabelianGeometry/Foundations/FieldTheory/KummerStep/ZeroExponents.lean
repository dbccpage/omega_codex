import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerStep.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

theorem existsPrimitiveRootAtGoodPlace_holds : ExistsPrimitiveRootAtGoodPlace := by
  intro K _ p l n a u hl hu
  obtain ⟨-, hp, hpl, hch, -, -⟩ := hu
  have hl0 : (l : HE.Cl K) ≠ 0 := by
    intro h0
    have h1 : ((l : u) : HE.Cl K) = 0 := by simpa using h0
    have h2 : (l : u) = 0 := Subtype.ext h1
    have h3 : (l : ClosureResidueField u) = 0 := by
      rw [← map_natCast (IsLocalRing.residue u), h2, map_zero]
    rw [CharP.cast_eq_zero_iff (ClosureResidueField u) p] at h3
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).mp h3)
  exact ⟨hl0, exists_isPrimitiveRoot_of_isAlgClosed₄ hl.pos hl0⟩

end G
end PadicSections
