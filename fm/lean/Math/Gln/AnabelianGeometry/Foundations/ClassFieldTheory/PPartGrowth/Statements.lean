import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def ArtinSchreierClassesFiniteTorsion : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  (∃ x0 : B.HPlace ka K, x0.deg = 1) →
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    Finite (B.Pic0Tors (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) p) ∧
    ∃ V : AddSubgroup (constantExtensionSubfield p K), (V : Set (constantExtensionSubfield p K)).Finite ∧
      Nat.card (B.Pic0Tors (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) p) ≤ Nat.card V ∧
      (∀ a ∈ V, ∀ z : constantExtensionSubfield p K, z ^ p - z = a → a = 0) ∧
      ∀ a ∈ V, ∀ P : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K), ∃ b : constantExtensionSubfield p K, a - (b ^ p - b) ∈ P.1

def OrderPHeckeCountBound : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (f : ℕ) (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    Finite (B.Pic0Tors (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) p) →
    (HeckeCharacterSet l (∅ : Finset (B.HPlace ka1 K1)) p).Finite ∧
      Nat.card (HeckeCharacterSet l (∅ : Finset (B.HPlace ka1 K1)) p) ≤
        p * Nat.card (B.Pic0Tors (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) p)

def UnramifiedClassesInConstExt : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (x0 : B.HPlace ka K), x0.deg = 1 →
  ∀ ch ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) p, TrivAt x0 ch →
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  ∀ V : AddSubgroup (constantExtensionSubfield p K), (V : Set (constantExtensionSubfield p K)).Finite →
    (∀ a ∈ V, ∀ z : constantExtensionSubfield p K, z ^ p - z = a → a = 0) →
    (∀ a ∈ V, ∀ P : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K), ∃ b : constantExtensionSubfield p K, a - (b ^ p - b) ∈ P.1) →
    ∃ (f : ℕ) (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f ∧ FiniteDimensional K K1 ∧
    (∃ et0 : HE.GK K →* (PadicAlgCl l)ˣ, et0.ker = K1.fixingSubgroup ∧
      IsOpen ((K1.fixingSubgroup : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
      ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → et0 i = 1) ∧
    ∃ (ka1 : Type) (_ : Field ka1) (_ : Finite ka1) (_ : CharP ka1 p) (_ : Algebra ka1 K1),
      B.IsFunField ka1 K1 ∧ Nat.card ka1 = Nat.card ka ^ f ∧
      ∃ pi1 : B.HPlace ka1 K1 → K1ˣ, (∀ V, B.IsUnif V (pi1 V : K1)) ∧
      (∃ V1 : AddSubgroup K1, (V1 : Set K1).Finite ∧ Nat.card V ≤ Nat.card V1 ∧
        (∀ a ∈ V1, ∀ (z : K1) (c : ka1), z ^ p - z + algebraMap ka1 K1 c = a → a = 0) ∧
        (∀ a ∈ V1, ∀ x : B.HPlace ka1 K1, ∃ b : K1, a - (b ^ p - b) ∈ x.1)) ∧
      (∃ x1 : B.HPlace ka1 K1, x1.deg = 1) ∧
      ∃ ch1 ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka1 K1)) p,
        HasPullbackValues pi (∅ : Finset (B.HPlace ka1 K1)) ch (fun w => ch1 (piE pi1 (Finsupp.single w 1)))

theorem cFPGrow_of (h1 : ArtinSchreierClassesFiniteTorsion) (h2 : OrderPHeckeCountBound) (hR : UnramifiedClassesInConstExt) : OrderPCharacterPullbackConstExt := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi x0 hdeg ch hch hT0
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨hPf, V, hVf, hVc, hVi, hVu⟩ := h1 p hp ka K hK ⟨x0, hdeg⟩
  obtain ⟨f, K1, hCE, hfd, het0, ka1, _, _, _, _, hK1, hcard, pi1, hpi1,
    ⟨V1, hV1f, hV1c, hV1i, hV1u⟩, hx1, ch1, hch1, hrel⟩ :=
    hR l p hp hlp ka K hK pi hpi x0 hdeg ch hch hT0 V hVf hVi hVu
  obtain ⟨hHf, hHc⟩ := h2 l p hp hlp ka K hK f K1 hCE hfd ka1 hK1 hPf
  refine ⟨f, K1, hCE, hfd, het0, ka1, inferInstance, inferInstance, inferInstance, inferInstance,
    hK1, hcard, pi1, hpi1, ⟨V1, hV1f, hV1i, hV1u, hHf, ?_, hx1⟩, ch1, hch1, hrel⟩
  exact hHc.trans (Nat.mul_le_mul_left p (hVc.trans hV1c))

end FunctionFieldLFunctionRoots
end G
end PadicSections
