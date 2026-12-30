import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.GenericCurveStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierFamily.OpenKernel

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem kloostermanOpenStabilizer_holds : KloostermanOpenStabilizer := by
  intro l _ _ F _ _ _ _ c d _ Y _ _ z y σ κ io hG n x
  classical
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base (RatFuncClosure F) Y hG.1
  obtain ⟨D0, hD0⟩ := QuotientAddGroup.mk_surjective (x : PicardZero (RatFuncClosure F) Y)
  choose T hT using exists_finset_fixing_imp_push_eq hunif hdiv
  choose S hS using fun f : Y =>
    exists_finset_fixing_imp_apply_eq z y σ (isKloostermanGenericCurve_sig hG) hG.2.2.2.2.2.2.1 f (hG.2.2.2.2.1 f)
  refine isOpen_fiber_of_mul_right_invariant
    (fun g => Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g) (l ^ n) x)
    ((D0.1.support.biUnion T).biUnion S) (fun g u hu => ?_) x
  have hV : ∀ V ∈ D0.1.support, HPlace.push (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) u) V = V := by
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
