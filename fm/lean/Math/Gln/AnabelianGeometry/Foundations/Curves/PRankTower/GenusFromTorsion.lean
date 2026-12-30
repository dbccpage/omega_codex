import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PRank.Cartier
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.CartierPullback
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.DivisibilityFinitenessCount

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem card_picTors_eq_pow_two_mul_genus {k F : Type} [Field k] [IsAlgClosed k] [CharP k 2] [Field F] [Algebra k F]
    (hs : V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (g : ℕ)
    (hg : IsGenus k F g) : Nat.card (picTors k F l) = l ^ (2 * g) := by
  have hl0 : (l : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k 2]
    intro h
    exact hl2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).1 h).symm
  exact (PadicSections.K.picTorsionCardOverPrimeClosure_holds k F (Or.inr hs) hF g hg l hl.one_lt.le hl0).2

theorem exists_common_genus_of_card_picTors_eq {k F k' F' : Type} [Field k] [IsAlgClosed k] [CharP k 2] [Field F]
    [Algebra k F] [Field k'] [IsAlgClosed k'] [CharP k' 2] [Field F'] [Algebra k' F']
    (hs : V.IsAlgebraicOverFiniteField k) (hs' : V.IsAlgebraicOverFiniteField k') (hF : IsFunField k F) (hF' : IsFunField k' F')
    {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (hP : Nat.card (picTors k F l) = Nat.card (picTors k' F' l)) :
    ∃ g : ℕ, IsGenus k F g ∧ IsGenus k' F' g := by
  obtain ⟨g, hg⟩ := (PadicSections.V.CBaseT_base k F hF).1
  obtain ⟨g', hg'⟩ := (PadicSections.V.CBaseT_base k' F' hF').1
  rw [card_picTors_eq_pow_two_mul_genus hs hF hl hl2 g hg, card_picTors_eq_pow_two_mul_genus hs' hF' hl hl2 g' hg'] at hP
  have := Nat.pow_right_injective hl.two_le hP
  have hgg : g = g' := by omega
  exact ⟨g, hg, hgg ▸ hg'⟩

end G
end PadicSections
