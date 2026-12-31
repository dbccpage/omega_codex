import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPlaces.Surjectivity

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open UltraproductMembership UltraproductValuationSubring UltraproductCommonPole UltraproductPoleCombination LimitPlaceSurjectivity

def HypPlaces (g : ℤ) : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F →
    B.IsGenus K F g → Nonempty (B.HPlace K F)

def HypOnePole (g : ℤ) : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F →
    B.IsGenus K F g → ∀ Q : B.HPlace K F, ∃ f : F, f ∉ Q.1 ∧
    (∀ P : B.HPlace K F, P ≠ Q → f ∈ P.1) ∧ functionDegree₂ K F f ≤ (g + 1).toNat

def HypPoleBound (g : ℤ) : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F →
    B.IsGenus K F g → ∀ (Q : B.HPlace K F) (x y : F), x ∉ Q.1 → y * x⁻¹ ^ functionDegree₂ K F y ∈ Q.1

def HypPoleCount (g : ℤ) : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F →
    B.IsGenus K F g → ∀ x : F, {Q : B.HPlace K F | x ∉ Q.1}.Finite ∧
    {Q : B.HPlace K F | x ∉ Q.1}.ncard ≤ functionDegree₂ K F x

def HypRel (g : ℤ) : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F →
    B.IsGenus K F g → ∀ (a b : F) (N : ℕ), a ≠ 0 → b ≠ 0 → functionDegree₂ K F a ≤ N → functionDegree₂ K F b ≤ N →
    (∀ Q : B.HPlace K F, ¬(a ∉ Q.1 ∧ b ∉ Q.1)) → ∃ c : ℕ × ℕ → K, c (0, 0) ≠ 0 ∧
      ∑ p ∈ Finset.range (N + 2) ×ˢ Finset.range (N + 2), algebraMap K F (c p) * a⁻¹ ^ p.1 * b⁻¹ ^ p.2 = 0

def HypComb (g : ℤ) : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F →
    B.IsGenus K F g → ∀ (t a b : F), a ≠ 0 → b ≠ 0 → ∃ c : K, a⁻¹ + algebraMap K F c * b⁻¹ ≠ 0 ∧
    ∀ Q : B.HPlace K F, t ∉ Q.1 → (a ∈ Q.1 ∨ b ∈ Q.1) → (a⁻¹ + algebraMap K F c * b⁻¹)⁻¹ ∈ Q.1

variable (U : Ultrafilter ℕ) {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem limit_places_eq_ultraproduct_places {g : ℤ} (H0 : HypPlaces g) (H1 : HypOnePole g) (H2 : HypPoleBound g)
    (H3 : HypPoleCount g) (H4 : HypRel g) (H5 : HypComb g) (hs : Std (k := k) (L := L) g)
    (S : IntermediateField (UP U k) (UP U L)) (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) :
    ∃ pl, A3 S pl := by
  have h1 : OnePoleAt k L (g + 1).toNat := fun i Q => H1 (k i) (L i) (hs i).1 (hs i).2.1 (hs i).2.2 Q
  refine ⟨ultraproductPlaceOfSequence hS h1, fun P x => Iff.rfl, ?_, limitPlace_eq_iff₂ hS h1⟩
  exact limitPlace_surjective₃ hS h1 (fun i => H0 (k i) (L i) (hs i).1 (hs i).2.1 (hs i).2.2)
    (fun i => H2 (k i) (L i) (hs i).1 (hs i).2.1 (hs i).2.2)
    (fun i => H3 (k i) (L i) (hs i).1 (hs i).2.1 (hs i).2.2)
    (fun i => H4 (k i) (L i) (hs i).1 (hs i).2.1 (hs i).2.2)
    (fun i => H5 (k i) (L i) (hs i).1 (hs i).2.1 (hs i).2.2)

end UltralimitFunctionField
end G
end PadicSections
