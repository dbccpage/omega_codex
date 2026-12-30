import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.IndependenceOfExtension
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.RestrictionOfSystems
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.UnitNorms
import Gln.AnabelianGeometry.Foundations.TraceFormula.TwistedConjugacy.Part02
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.Transfer
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics

theorem extensionIndependenceImplications_holds : ExtensionIndependenceImplications := fun e b =>
  ⟨independentOfExtension_of_premises e b, unitNorms_first_lemma_of_premises e b, commutantBound_of_hilbertNinety e b, fun l => ⟨charpolyNearUnipotent_of_localNorm e b l, onePlusIdealIndexAndLang_of_localNorm e b l⟩, heckeKernelTransfer_of_premises e b,
    kernelTransfer_of_heckeTransfer e b, bh_of_e0 e, orbitalIntegral_second_lemma_of_commutantBound e b⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
