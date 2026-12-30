import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part10


noncomputable section

namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module

section
variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω'] {r : ℕ} {C : Fin r → IntermediateField Ω Ω'}

theorem exists_intertwining_geometric_element_atEveryPrime {g σ a} {ρ : End ℂ_[p] (CurveHomProduct p C)} (h : IsCurvePermutingAction C g σ a ρ) (i) (v : Ge (C (σ i))) : ∃ u : Ge (C i), ∀ z, v.1 (a i z) = a i (u.1 z) := by
  let e : Ω' ≃+* Ω' := (a i).trans (v.1.toRingEquiv.trans (a i).symm)
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := e) fun z => ?_, algEquiv_mem_geometricGroup _⟩, fun z => ?_⟩
  · show (a i).symm (v.1 (a i z.1)) = z.1
    rw [RingEquiv.symm_apply_eq]
    exact v.1.commutes ⟨a i z.1, ((h i).2.1 _).2 z.2⟩
  · show v.1 (a i z) = a i ((a i).symm (v.1 (a i z)))
    rw [RingEquiv.apply_symm_apply]

end

end ProPGrothendieck.MotivicMarkedExtensions
