import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.GenericCurveStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierFamily.PlaceStabilizerOpen
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierFamily.OpenFibres
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem push_genericCurveGaloisAut_mul {F : Type} [Field F] {Y : Type} [Field Y] [Algebra (RatFuncClosure F) Y]
    (σ : HE.GK (RatFunc F) →* RingAut Y)
    (hσ : ∀ g c, σ g (algebraMap (RatFuncClosure F) Y c) = algebraMap (RatFuncClosure F) Y (g c))
    (g u : HE.GK (RatFunc F)) (V : HPlace (RatFuncClosure F) Y) :
    HPlace.push (GenericCurveGaloisAut σ hσ (g * u)) V =
      HPlace.push (GenericCurveGaloisAut σ hσ g) (HPlace.push (GenericCurveGaloisAut σ hσ u) V) := by
  apply Subtype.ext
  ext a
  simp only [HPlace.push, GenericCurveGaloisAut, ValuationSubring.mem_comap, map_mul]
  rfl

theorem picTorsion_open_stabilizer : PicTorsionOpenStabilizer := by
  intro l p _ hp hp2 hlp F _ _ _ hF Y _ _ z y σ κ hG c x
  classical
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base (RatFuncClosure F) Y hG.1
  obtain ⟨D0, hD0⟩ := QuotientAddGroup.mk_surjective (x : PicardZero (RatFuncClosure F) Y)
  choose T hT using exists_finset_fixing_imp_push_eq hunif hdiv
  choose S hS using fun f : Y =>
    exists_finset_fixing_imp_apply_eq z y σ hG.2.2.2.2.1 hG.2.2.2.2.2.1 f (hG.2.2.2.1 f)
  refine isOpen_fiber_of_mul_right_invariant
    (fun g => Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ hG.2.2.2.2.1 g) (l ^ c) x)
    ((D0.1.support.biUnion T).biUnion S) (fun g u hu => ?_) x
  have hV : ∀ V ∈ D0.1.support, HPlace.push (GenericCurveGaloisAut σ hG.2.2.2.2.1 u) V = V := by
    intro V hV
    refine hT V _ fun f hf => hS f u fun s hs => hu s ?_
    exact Finset.mem_biUnion.2 ⟨f, Finset.mem_biUnion.2 ⟨V, hV, hf⟩, hs⟩
  apply Subtype.ext
  change PicardZero.push _ _ (x : PicardZero (RatFuncClosure F) Y) = PicardZero.push _ _ (x : PicardZero (RatFuncClosure F) Y)
  rw [← hD0]
  simp only [PicardZero.push, QuotientAddGroup.map_mk]
  congr 1
  apply Subtype.ext
  change HDiv.push _ D0.1 = HDiv.push _ D0.1
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  apply Finsupp.mapDomain_congr
  intro V hV'
  rw [push_genericCurveGaloisAut_mul, hV V hV']

end G
end PadicSections
