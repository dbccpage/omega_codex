import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter
theorem join_aux (R : ℕ → ℕ → Prop) (se : A.OneLevelConclusion) (q1 : Q1) (q2 : A.Q2) (d3 : A.D3) (ci : A.OrdinaryTailsGiveRigidCharacters) (cn : A.CharacterAuxStatement) (ob : CuspidalOrbitLemma R) :
    ForAllCuspidalCurves fun p g f m c => R p g → f → (c ↔ m) :=
  fun p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π a b c d e f lo ng g n gn rg oc =>
  ⟨cn p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo n, fun m =>
    (ci p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo m).elim fun T t =>
      have fr : ∃ᶠ a in atTop, ∃ l : A.LayerWithFilledCusps h, Mw l 𝓘 a ∧ l.FilledLayerCondition ι j π :=
        (ob p Ω Q M C r x h 𝓘 hp fe mc ng g gn rg oc T t.1).mono fun _ o => o.imp fun l o =>
          ⟨o.1, se p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo l (t.2 l o.2)⟩
      d3 p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo
        (q2 p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo (fr.exists.elim fun _ o => o.nonempty)
          (q1 p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo fr))⟩
theorem join_of (se : A.OneLevelConclusion) (q1 : Q1) (q2 : A.Q2) (d3 : A.D3) (ci : A.OrdinaryTailsGiveRigidCharacters) (cn : A.CharacterAuxStatement) :
    (CuspidalOrbitLemma (fun p g => ∃ u, 2 * g = p ^ u + 1) → C0) ∧ (CuspidalOrbitLemma ⊤ → CanonicalCuspTheorem) :=
  ⟨fun ob => join_aux _ se q1 q2 d3 ci cn ob,
   fun ob p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π a b c d e f lo ng g n gn =>
    join_aux ⊤ se q1 q2 d3 ci cn ob p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo ng g n gn trivial⟩
end ProPGrothendieck.CurveTowers.W
