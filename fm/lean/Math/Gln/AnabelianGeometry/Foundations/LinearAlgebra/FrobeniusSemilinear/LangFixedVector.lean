import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.OneLevelStatements
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FrobeniusSemilinear.InjectiveFixedVector

noncomputable section

namespace PadicSections
namespace G

theorem a0_holds : AdditiveGroupProposition := by
  intro k W _ _ p s _ hp hs _ _ _ _ T hT
  have hq0 : ((p ^ s : ℕ) : k) = 0 :=
    (CharP.cast_eq_zero_iff k p (p ^ s)).2 (dvd_pow_self p (by omega))
  have hq2 : 2 ≤ p ^ s := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  exact exists_ne_zero_fixed_of_semilinear_injective (p ^ s) hq0 hq2 T.toAddMonoidHom T.injective hT v hv

end G
end PadicSections
