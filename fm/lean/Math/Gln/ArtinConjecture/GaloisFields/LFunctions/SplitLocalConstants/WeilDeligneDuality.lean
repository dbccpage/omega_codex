import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.ParameterDuality
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists

open scoped NumberField Classical Topology
open LocalCorrespondence LocalCorrespondence.LF
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality

theorem wdEpsDual {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) {x : LF} {n : ℕ} {V U : WD x n}
    (hU : V.IsDual U) {Φ : x.W} (hΦ : deg Φ = -1) (ψ : AddChar x.K Circle) (hc : Continuous ψ)
    (hn : ψ ≠ 1) (s : ℂ) : V.eps ε Φ ψ s * U.eps ε Φ ψ⁻¹ (1 - s) = 1 := by
  obtain ⟨M⟩ := Fin0.modelNonempty_holds x
  have hE : AgE ε M := ((mod_iff.1 (MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)) a ε r hL x M).2.1
  have K := Fin1.parameterFacts_holds dic
  have hc' : Continuous ⇑ψ⁻¹ := by
    have : (⇑ψ⁻¹ : x.K → Circle) = fun y => ψ (-y) := funext fun y => AddChar.inv_apply ψ y
    rw [this]; exact hc.comp continuous_neg
  obtain ⟨D, hD⟩ := (local_langlands_aux_statement_holds x).2 ψ hc hn
  obtain ⟨D', hD'⟩ := (local_langlands_aux_statement_holds x).2 ψ⁻¹ hc' (fun h => hn (inv_eq_one.1 h))
  rw [← hD', K.eps x M ε D' n U Φ _ hE hΦ, hD', ← hD, K.eps x M ε D n V Φ _ hE hΦ,
    (dic.dual x M n V U).1 hU]
  have : AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ⁻¹ = (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ)⁻¹ := AddChar.ext _ _ fun b => by
    simp [AutomorphicRepresentationsGL.Ld.pψ, AddChar.inv_apply]
  rw [this]
  exact epsPsiDual (K.good x M D.ψ D.cont D.ne) _ _

end ArtinGaloisProofs.SplitTateLocalConstantDuality
