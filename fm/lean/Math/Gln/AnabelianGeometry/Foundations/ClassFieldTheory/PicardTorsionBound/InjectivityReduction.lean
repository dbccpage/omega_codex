import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PicardTorsionBound.FromInjectivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.PicardTorsion
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtensionDefs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def PicTorsionInjConstClosure : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ n : ℕ, letI := constantExtensionAlgebra ka K
    ∃ j : B.Pic0Tors ka K n → B.Pic0Tors (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) n, Function.Injective j

def ConstClosureIso : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (f : ℕ) (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    (∀ z ∈ K1, z ∈ constantExtensionSubfield p K) →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    letI := constantExtensionAlgebra ka1 K1
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    ∃ (eK : closureConstantSubfield ka1 K1 ≃+* ClosureConstantField (K := K) p) (eF : ConstantFieldCompositum₃ ka1 K1 ≃+* constantExtensionSubfield p K),
      ∀ c : closureConstantSubfield ka1 K1, eF (algebraMap (closureConstantSubfield ka1 K1) (ConstantFieldCompositum₃ ka1 K1) c) =
        algebraMap (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) (eK c)

theorem cFP2Inj_of (hU : PicTorsionInjConstClosure) (hI : ConstClosureIso) : PicTorsionInjConstExt := by
  intro p hp ka K _ _ _ _ _ hK f K1 hCE hfd hKN ka1 _ _ _ _ hK1
  let _ := constantExtensionAlgebra ka1 K1
  let _ := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨j, hj⟩ := hU ka1 K1 hK1 p
  obtain ⟨eK, eF, he⟩ := hI p hp ka K hK f K1 hCE hfd hKN ka1 hK1
  exact ⟨fun x => PicZeroTorsionTransport.torsEquiv eK eF he p (j x),
    fun a b h => hj ((PicZeroTorsionTransport.torsEquiv eK eF he p).injective h)⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
