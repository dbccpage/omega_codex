import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.DecompositionGroupRepresentations
namespace WeilDeligneTheory
theorem mainW : T.Weil ∧ GaloisComparison.Kummer ∧ T.GrothendieckMonodromyTheorem ∧ (∀ m, 0 < m → T.SteinbergProperties m) ∧ (∀ m, T.Tame' m) ∧
    (∀ m, 0 < m → T.ChrFin m) ∧ ∀ m, AutomorphyLiftingStatement.IndLift m :=
  ⟨weil, kummer, groth, spFacts, tame', fun _ => chrFin, indLift⟩
end WeilDeligneTheory
