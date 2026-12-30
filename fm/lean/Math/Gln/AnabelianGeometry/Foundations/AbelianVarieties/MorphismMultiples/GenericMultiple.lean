import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismMultiples.IntegerMultiples
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GenericPoint
import Gln.AnabelianGeometry.Foundations.Assembly.CurvesAndJacobians.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.GenericPointMultiple

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties
namespace GenericMultiple

theorem genericMultiple_holds : Lemmas₃.MultipleOfGenericIsGeneric := by
  intro p k Ω _ _ _ hp hU g T₀ hT₀ a n hn hG
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hDg := PadicSections.G.DegreeGenericProof.degreeGenericPoint_of PadicSections.G.CurvesAndJacobiansMain.pp
  have hm' : T₀.Gen g (k0 k k Ω) (m • a) := PadicSections.G.GenericPointMultiples.gen_nsmul hT₀ hm hG
  rw [mul_smul]
  clear hn
  induction e with
  | zero => simpa using hm'
  | succ e ih =>
    rw [pow_succ', mul_smul]
    exact hDg p k k Ω hp hU g T₀ hT₀ _ ih

end GenericMultiple
end PadicSections.G.Mv
