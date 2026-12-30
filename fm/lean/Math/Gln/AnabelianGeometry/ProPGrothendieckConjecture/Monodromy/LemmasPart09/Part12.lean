import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part10

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
theorem mf_of_mc {p : ℕ} [Fact p.Prime] {κ Γ : Type} [Field κ] [Group Γ] [TopologicalSpace Γ] {ϖ : Γ → κ → κ} (f : Γ → ℂ_[p]) (h : IsCurveCohomologyTrace ϖ f) : IsCorrespondenceTrace₂ ϖ f :=
  h.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => .imp fun C => .imp fun ρ h => ⟨1, h.1, E.one_mem_span_correspondences C, fun g => ⟨.one_left (ρ g), (h.2 g).trans (congrArg _ (one_mul (ρ g)).symm)⟩⟩
theorem unionsOfCurves_holds : UnionsOfCurves := by
  intro p _ K κ Γ _ _ _ _ _ _ _ _ π _ _
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CharZero κ := Algebra.charZero_of_charZero K κ
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  exact ⟨mf_of_mc, exists_common_smoothCurveAction_trace_eq (fun e => (π e).toRingEquiv) E.finite_curve_classes⟩
end ProPGrothendieck.MonodromyTensorLemmas.V
