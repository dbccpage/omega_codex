import Mathlib

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] {q : ℕ} (b : Fin q → F)

abbrev GeneratedSubalgebra : Subalgebra k F := Algebra.adjoin k (Set.range b)

abbrev VGι (q N m : ℕ) : Type := (Fin N × Fin q) ⊕ (Fin m ⊕ Unit)

abbrev CopiesPolynomialRing (N m : ℕ) : Type := MvPolynomial (VGι q N m) (GeneratedSubalgebra k b)

def GeneratedSubalgebraPresentation : MvPolynomial (Fin q) k →ₐ[k] GeneratedSubalgebra k b :=
  aeval fun s => ⟨b s, Algebra.subset_adjoin ⟨s, rfl⟩⟩

theorem generatedSubalgebraPresentation_val (p : MvPolynomial (Fin q) k) : (GeneratedSubalgebraPresentation k b p : F) = aeval b p := by
  have : (GeneratedSubalgebra k b).val.comp (GeneratedSubalgebraPresentation k b) = aeval b := by
    ext s; simp [GeneratedSubalgebraPresentation]
  exact congrArg (fun φ => φ p) this

theorem generatedSubalgebraPresentation_surj : Function.Surjective (GeneratedSubalgebraPresentation k b) := by
  intro a
  have ha : (a : F) ∈ (aeval b : MvPolynomial (Fin q) k →ₐ[k] F).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  obtain ⟨p, hp⟩ := ha
  exact ⟨p, Subtype.ext (by rw [generatedSubalgebraPresentation_val]; exact hp)⟩

def PresentationPreimage (a : GeneratedSubalgebra k b) : MvPolynomial (Fin q) k := Function.surjInv (generatedSubalgebraPresentation_surj k b) a

theorem generatedSubalgebraPresentation_pre (a : GeneratedSubalgebra k b) : GeneratedSubalgebraPresentation k b (PresentationPreimage k b a) = a :=
  Function.surjInv_eq (generatedSubalgebraPresentation_surj k b) a

variable {N m : ℕ}

def CopyEmbedding (j : Fin N) : MvPolynomial (Fin q) k →ₐ[k] CopiesPolynomialRing k b N m :=
  aeval fun s => X (Sum.inl (j, s))

def CoefficientVariable (r : Fin m) : CopiesPolynomialRing k b N m := X (Sum.inr (Sum.inl r))

def InverseVariable : CopiesPolynomialRing k b N m := X (Sum.inr (Sum.inr ()))

def CopyDifferenceProduct (σw : Fin N → Fin q) (σp : Fin N → Fin N → Fin q) : CopiesPolynomialRing k b N m :=
  (∏ j, (CopyEmbedding k b j (X (σw j)) - C ⟨b (σw j), Algebra.subset_adjoin ⟨σw j, rfl⟩⟩)) *
    ∏ i, ∏ j, (if i < j then CopyEmbedding k b i (X (σp i j)) - CopyEmbedding k b j (X (σp i j)) else 1)

def JetRelationSet {n : ℕ} (ph : Fin m → GeneratedSubalgebra k b) (jp : Fin n → Fin m → GeneratedSubalgebra k b) (r0 : Fin m)
    (σw : Fin N → Fin q) (σp : Fin N → Fin N → Fin q) : Set (CopiesPolynomialRing k b N m) :=
  {x | ∃ j p, p ∈ RingHom.ker (GeneratedSubalgebraPresentation k b) ∧ x = CopyEmbedding k b j p} ∪
  {CoefficientVariable k b r0 - 1} ∪
  {x | ∃ j i, x = ∑ r, CoefficientVariable k b r * CopyEmbedding k b j (PresentationPreimage k b (jp i r))} ∪
  {∑ r, CoefficientVariable k b r * C (ph r)} ∪
  {InverseVariable k b * CopyDifferenceProduct k b σw σp - 1}

abbrev JetRelationRing {n : ℕ} (ph : Fin m → GeneratedSubalgebra k b) (jp : Fin n → Fin m → GeneratedSubalgebra k b) (r0 : Fin m)
    (σw : Fin N → Fin q) (σp : Fin N → Fin N → Fin q) : Type :=
  CopiesPolynomialRing k b N m ⧸ Ideal.span (JetRelationSet k b ph jp r0 σw σp)

example {n : ℕ} (ph : Fin m → GeneratedSubalgebra k b) (jp : Fin n → Fin m → GeneratedSubalgebra k b) (r0 : Fin m)
    (σw : Fin N → Fin q) (σp : Fin N → Fin N → Fin q) :
    Algebra.FiniteType (GeneratedSubalgebra k b) (JetRelationRing k b ph jp r0 σw σp) := inferInstance

end G
end PadicSections

end
