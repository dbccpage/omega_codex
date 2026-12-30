import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.ReductionToSpecialization

noncomputable section

namespace PadicSections
namespace G
namespace SpecialisationStatements

open B UltralimitFunctionField

def ApproximateSpecialisationsExist : Prop :=
  ∀ (ka k0 : Type) [Field ka] [Field k0] (p : ℕ), Countable ka → p.Prime → CharP ka p →
    IsAlgClosed k0 → CharP k0 p →
    ∃ r : ka → ℕ → k0, ∀ s : Finset ka, ∀ᶠ i in Filter.cofinite,
      ∃ φ : Subring.closure (s : Set ka) →+* k0,
        ∀ (a : ka) (ha : a ∈ Subring.closure (s : Set ka)), φ ⟨a, ha⟩ = r a i

def PlaneCurveFunctionFieldStatement : Prop :=
  ∀ (k0 : Type) [Field k0], IsAlgClosed k0 → ∀ (G : Polynomial (Polynomial k0)) (e : ℕ),
    G ≠ 0 → 1 ≤ G.natDegree → (∀ b, (G.coeff b).natDegree ≤ e) →
    ∃ (L0 : Type) (_ : Field L0) (_ : Algebra k0 L0) (t y : L0),
      B.IsFunField k0 L0 ∧ Transcendental k0 t ∧
      G.eval₂ (Polynomial.eval₂RingHom (algebraMap k0 L0) t) y = 0 ∧
      IntermediateField.adjoin k0 ({t, y} : Set L0) = ⊤ ∧
      1 ≤ functionDegree₂ k0 L0 t ∧ functionDegree₂ k0 L0 t ≤ G.natDegree ∧ functionDegree₂ k0 L0 y ≤ e ∧
      LinearIndependent (IntermediateField.adjoin k0 ({t} : Set L0))
        (fun b : Fin (functionDegree₂ k0 L0 t) => y ^ (b : ℕ)) ∧
      ∃ g : ℕ, B.IsGenus k0 L0 g ∧ g ≤ G.natDegree * e

def LimitPolynomialStatement : Prop :=
  ∀ (U : Ultrafilter ℕ) (k L : ℕ → Type) [∀ i, Field (k i)] [∀ i, Field (L i)]
    [∀ i, Algebra (k i) (L i)] (g : ℤ) (m e : ℕ) (t y : ∀ i, L i),
    Std (k := k) (L := L) g → 1 ≤ m →
    (∀ i, functionDegree₂ (k i) (L i) (t i) = m) → (∀ i, functionDegree₂ (k i) (L i) (y i) ≤ e) →
    (∀ i, LinearIndependent (IntermediateField.adjoin (k i) ({t i} : Set (L i)))
      (fun b : Fin m => y i ^ (b : ℕ))) →
      Transcendental (UP U k) (mk U t) ∧
        ∀ x ∈ BoundedDegreeClasses (k := k) (L := L) U,
          x ∈ IntermediateField.adjoin (UP U k) ({mk U t, mk U y} : Set (UP U L))

end SpecialisationStatements
end G
end PadicSections
