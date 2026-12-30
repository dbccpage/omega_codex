import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.TorsionPoints.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.TorsionPoints.RankFromFixedPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.TorsionPoints.PrimePartOfProducts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.FrobeniusFixedClasses.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.RiemannRoch.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.ZetaFunction.ClassNumbersFromZeta
import Gln.AnabelianGeometry.PadicSection.Covers.Canonical
import Gln.AnabelianGeometry.PadicSection.Excision.Hurwitz
import Gln.AnabelianGeometry.PadicSection.Excision.KummerClasses

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ AbsoluteGrothendieck.PicTorsionPairing
open Covers (coordinateStep canonicalStep)
open scoped IntermediateField

variable {p n : ℕ} [Fact p.Prime] {R R' : Type} [Field R] [Algebra (AlgebraicClosure (ZMod p)) R]

theorem card_unramified_classes (hR : IsCurve (AlgebraicClosure (ZMod p)) R) (hn : n.Prime) (hp : n ≠ p) :
    ∃ g : ℕ, genus (AlgebraicClosure (ZMod p)) R = g ∧
      Nat.card (QuotientGroup.mk (s := (powMonoidHom n : Rˣ →* Rˣ).range) ''
        {u : Rˣ | ∀ O : ValuationSubring R, IsPlace (AlgebraicClosure (ZMod p)) O →
          ∃ h, O.valuation u = O.valuation h ^ n}) = n ^ (2 * g) := by
  obtain ⟨_, _, _, -⟩ := coordinateStep _ R hR
  obtain ⟨g, e, hg⟩ := (canonicalStep p (AlgebraicClosure (ZMod p)) { F := R }).2.1
  exact ⟨g, e, (card_kummerClasses (κ := AlgebraicClosure (ZMod p)) { F := R } hn.ne_zero).trans
    (torsionPoints_lemma2 curveRiemannRoch_holds classNumbersFromZeta_holds frobeniusFixedClassNumber_holds prime_part_prod_one_sub_pow rank_of_fixed_point_growth p { F := R } g n hg
      (CharP.cast_ne_zero_of_ne_of_prime _ hn hp.symm))⟩

theorem genus_kummer [Field R'] [Algebra (AlgebraicClosure (ZMod p)) R'] [Algebra R R']
    [IsScalarTower (AlgebraicClosure (ZMod p)) R R'] (hR : IsCurve (AlgebraicClosure (ZMod p)) R)
    (hR' : IsCurve (AlgebraicClosure (ZMod p)) R') (hn : n.Prime) (hp : n ≠ p) {u : R} {s : R'}
    (hs : s ^ n = algebraMap R R' u) (hgen : R⟮s⟯ = ⊤) (hu : ∀ h : R, h ^ n ≠ u)
    (hdiv : ∀ O : ValuationSubring R, IsPlace (AlgebraicClosure (ZMod p)) O →
      ∃ h, O.valuation u = O.valuation h ^ n) :
    genus (AlgebraicClosure (ZMod p)) R' + n = n * genus (AlgebraicClosure (ZMod p)) R + 1 := by
  obtain ⟨_, _, _, d, x, dx⟩ := coordinateStep _ R hR
  obtain ⟨_, _, _, d', x', dx'⟩ := coordinateStep _ R' hR'
  obtain ⟨g, e, hg⟩ := (canonicalStep p (AlgebraicClosure (ZMod p)) { F := R }).2.1
  obtain ⟨g', e', hg'⟩ := (canonicalStep p (AlgebraicClosure (ZMod p)) { F := R' }).2.1
  rw [e, e']
  exact_mod_cast hurwitz_of_kummer p (C := { F := R }) (C' := { F := R' }) hg hg' dx dx' hn hp hs hgen hu
    fun V => hdiv V.1 ⟨V.2.2, V.2.1⟩

end MainClauses.AnabelianReciprocity.PadicSection.Excision
