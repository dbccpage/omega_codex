import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.TrivialActions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.MembershipUniqueness

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles

theorem movingCusp_MA_of_everyTypeOccurs_CU : EveryTypeOccurs → HyperbolicSurfaceCuspLemma → ExistsExtensionWithFixedCusp := by
  intro hE hCU p _ n
  have sp : IsSubPadic p ℚ := ⟨ℚ_[p], _, inferInstance, ⟨∅, Subsingleton.elim _ _⟩, ⟨algebraMap ℚ ℚ_[p]⟩⟩
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
    convert AlgebraicClosure.instIsAlgClosure ℚ
  have pf := isProfiniteGroup_galoisGroup ℚ (AlgebraicClosure ℚ)
  have ar := places_lemma_one_holds p ℚ (AlgebraicClosure ℚ)
  obtain ⟨P, _, _, _, ⟨T⟩⟩ := hE p 0 (n + 3 + 1)
  obtain ⟨E', _, _, _, j, π, h1, h2, h3, h4⟩ := exists_extension_cyclotomic_action_on_cusps p ℚ (AlgebraicClosure ℚ) sp (by omega) T
  obtain ⟨F, E, _, _, _, _, _, _, M, d, d1, d2, A⟩ := exists_filled_cusp_extension quotientRelation_QS_holds hCU _ ar.1 (by omega) T j π h1 h2 h3 h4
  exact ⟨F, E, P, E', _, _, ‹_›, _, _, ‹_›, _, _, ‹_›, _, _, ‹_›, M, d, d1, d2, A⟩
end ProPGrothendieck.CuspidalExtension
