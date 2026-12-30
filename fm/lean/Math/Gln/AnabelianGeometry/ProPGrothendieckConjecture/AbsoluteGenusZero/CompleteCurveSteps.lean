import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Tower

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField
def CompleteCurveMapsFreeValues : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω Ω' : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] (C : IntermediateField Ω Ω'), Nonempty (Ω →+* PadicAlgCl p) → Cv C ∅ →
  ∃ (g : ℕ) (x : Fin g ⊕ Fin g → Ge C), IsFunctionFieldOfGenus Ω C g ∧ Function.Bijective (fun l : H1 p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C)) => l.1 ∘ x) ∧ Set.BijOn (· ∘ x) (PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C))) Set.univ
def HomsConstantFieldExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω Ω' F : Type) [Field Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F]
  (ι : Ω →+* PadicAlgCl p) (J : Ω' →+* F) (C : IntermediateField Ω Ω') (C' : IntermediateField (PadicAlgCl p) F), (∀ c, J (algebraMap Ω Ω' c) = algebraMap _ F (ι c)) → Cv C ∅ → Cv C' ∅ →
  C' = adjoin _ (J '' C) → ∃ r : Ge C' →* Ge C, Continuous r ∧ Function.Surjective r ∧ (∀ u z, J ((r u).1 z) = u.1 (J z)) ∧ Set.BijOn (· ∘ r) (PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C))) (PadicComplexHoms p (MaxProPUnramifiedKernel C' ∅ p : Set (Ge C')))
end ProPGrothendieck.AbsoluteGenusZero
