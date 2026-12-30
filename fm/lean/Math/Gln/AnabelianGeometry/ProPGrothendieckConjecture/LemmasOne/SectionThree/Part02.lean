import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionThree.Part05

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open scoped Classical

theorem torsionRankAndQuaternionAction_holds : TorsionRankAndQuaternionAction := by
  intro l _ Ω κ _ _ b a ε k Λ
  exact ⟨not_linearIndependent_three_of_log_eq_zero Λ.E, exists_ne_zero_log_eq_zero Λ.E, fun e h hI _ => eq_zero_of_log_eq_zero_of_endo Λ.E Λ.Y (not_linearIndependent_three_of_log_eq_zero Λ.E) e h hI⟩
end ProPGrothendieck.ProPGrothendieckLemmas
