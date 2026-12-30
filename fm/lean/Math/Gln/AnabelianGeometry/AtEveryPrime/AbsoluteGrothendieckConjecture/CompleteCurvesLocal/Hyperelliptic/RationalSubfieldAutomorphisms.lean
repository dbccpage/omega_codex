import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Hyperelliptic.RationalSubfieldAutomorphisms

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
open scoped IntermediateField

noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem hy_key2_atEveryPrime (σ : M ≃ₐ[k] M) {t : M} (h2 : Module.finrank k⟮t⟯ M = 2)
    (hσ : σ t ∈ k⟮t⟯) {P : Place k M} (hP : t ∉ P.1) (hP' : σ t ∉ P.1) :
    ∃ V : Place k M, ∀ z : M, z ∈ V.1 ↔ σ (σ z) ∈ V.1 := by
  have st : ∀ Q : Place k M, t ∉ Q.1 → t ∉ (placePreimage σ Q).1 := fun Q hQ h => hP' (mem_place_of_poles_of_mem_adjoin hσ hP hQ h)
  rcases at_most_two_poles_of_finrank_two h2 hP (st _ hP) (st _ (st _ hP)) with h | h | h
  · exact ⟨P, fun z => by rw [← mem_placePreimage, ← h, ← mem_placePreimage, ← h]⟩
  · exact ⟨P, fun z => by rw [← mem_placePreimage, ← mem_placePreimage, ← h]⟩
  · exact ⟨placePreimage σ P, fun z => by rw [← mem_placePreimage σ (placePreimage σ P), ← h, ← mem_placePreimage σ (placePreimage σ P), ← h]⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase
