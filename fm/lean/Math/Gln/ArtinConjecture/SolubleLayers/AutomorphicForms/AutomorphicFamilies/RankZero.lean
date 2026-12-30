import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
namespace ArtinSoluble.X.Fr

theorem P8zero_holds : ArtinGalois.AsaiFamilyMasses.P8zero := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨⟨0, fun _ _ _ _ => ⟨0, fun _ π h => absurd h (Quotient.out π).1.pos.not_ge⟩⟩,
    fun _ _ _ _ => ⟨0, 0, fun _ _ _ => ⟨0, fun _ _ => ⟨0, fun _ _ _ _ _ _ _ _ h => by simp at h⟩⟩⟩⟩

end ArtinSoluble.X.Fr
