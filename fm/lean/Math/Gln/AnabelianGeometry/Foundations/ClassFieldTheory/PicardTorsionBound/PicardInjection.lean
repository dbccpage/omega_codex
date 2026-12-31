import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PicardTorsionBound.PrincipalDescent

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PicConorm

open B DivisorConorm PrincipalDivisorDescent

attribute [local instance] constantExtensionAlgebra

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

def up0 (hK : IsFunField ka K) : DegreeZeroDivisors ka K →+ DegreeZeroDivisors (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) :=
  AddMonoidHom.codRestrict ((upHom hK).comp (DegreeZeroDivisors ka K).subtype) _ (fun D => by
    show degHom _ _ (upHom hK D.1) = 0
    have h1 := deg_conormDivisor constExtPlacesCard_holds hK D.1
    have h2 : degHom ka K D.1 = 0 := D.2
    exact h1.trans h2)

def upPic (hK : IsFunField ka K) (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) : PicardZero ka K →+ PicardZero (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) :=
  QuotientAddGroup.map _ _ (up0 hK) (fun x hx => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    exact upHom_mem_prin hK hB.1 x.1 hx)

theorem upPic_inj (hK : IsFunField ka K) (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) :
    Function.Injective (upPic hK hB) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    have h1 : (QuotientAddGroup.mk (up0 hK D) : PicardZero (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) = 0 := hx
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h1
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact mem_prin_of_upHom_mem_prin hK hB D.1 D.2 h1

theorem cFP2UpInj_of (hB : FunctionFieldLFunctionRoots.Base) : FunctionFieldLFunctionRoots.PicTorsionInjConstClosure := by
  intro ka K _ _ _ _ hK n
  let hB1 := hB ka K hK
  refine ⟨fun x => ⟨upPic hK hB1 x.1, by
    change n • _ = 0
    rw [← map_nsmul, show n • x.1 = 0 from x.2, map_zero]⟩, fun a b h => ?_⟩
  exact Subtype.ext (upPic_inj hK hB1 (congrArg Subtype.val h))

theorem orderPHeckeCountBoundSep_of_constClosureIso (hB : FunctionFieldLFunctionRoots.Base) (hF : FunctionFieldLFunctionRoots.FunctionFieldDivisorFiniteness) (hI : FunctionFieldLFunctionRoots.ConstClosureIso) : FunctionFieldLFunctionRoots.OrderPHeckeCountBoundSep :=
  FunctionFieldLFunctionRoots.cFP2L2_of hB hF (FunctionFieldLFunctionRoots.cFP2Inj_of (cFP2UpInj_of hB) hI)

end PicConorm
end G
end PadicSections
