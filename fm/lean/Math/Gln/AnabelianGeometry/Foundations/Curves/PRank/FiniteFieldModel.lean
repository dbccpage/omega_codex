import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FiniteFieldCounts.FrobeniusOnPlaces
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FiniteFieldCounts.LargeDegreeCount
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FiniteFieldCounts.CanonicalDegreeCount
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.EffectiveInvariantDivisors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.PicardIsomorphism
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

namespace PadicSections
namespace G

open PadicSections.K PadicSections.B

theorem BTr3Ax_of (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hp : p.Prime) (hc : CharP k p) (hk : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) (g : ℕ)
    (hg : IsGenus k F g) (o : PadicSections.O.FrobeniusModel p k F) :
    AbstractFrobeniusSetting (HPlace k F) (PlacePermOfAut o.pi) o.P0 (Prin k F) (p ^ o.s) g := by
  obtain ⟨h1, h2, h3, h4⟩ := modelPlacePermProperties_holds p k F hp hc hk hF o
  exact
    { two_le := le_trans hp.two_le (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp o.s_pos) p)
      fix0 := o.P0_rat
      degree_principal := h1
      principalIffMapPrincipal := h2
      fin := h3
      per := h4
      cnt := invariantEffectiveCountLargeDegree_of_lines invariantEffectiveDivisorsAsLines_holds p k F hp hc hk hF g hg o
      cntK := fun hg1 r hr => invariantEffectiveCountCanonical_of_lines invariantEffectiveDivisorsAsLines_holds p k F hp hc hk hF g hg hg1 o r hr }

theorem BTr3Ax_tors (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hk : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) (n : ℕ) (hn : 1 ≤ n) :
    {x : AbstractPicZero (HPlace k F) (Prin k F) | n • x = 0}.Finite ∧
      Nat.card {x : PicardZero k F | n • x = 0} =
        Nat.card {x : AbstractPicZero (HPlace k F) (Prin k F) | n • x = 0} := by
  obtain ⟨e⟩ := picZeroIsoAbstractPicZero_holds k F hF
  exact ⟨torsion_finite_of_addEquiv e n (picZero_torsion_finite_of_algebraicOverFiniteField k F hk hF n hn), card_torsion_eq_of_addEquiv e n⟩

end G
end PadicSections
