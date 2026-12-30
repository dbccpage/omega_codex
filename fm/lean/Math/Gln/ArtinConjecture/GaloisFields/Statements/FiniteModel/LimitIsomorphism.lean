import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.OpenLevel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def LimIsoF : Prop := ∀ (B : Base) (A : Subring (Ql B.p)) (I : ℕ → Ideal A) (rankAtPoint rkZ : ℕ → ℕ)
  (dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) A) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A)
  (ι κ τ : Type) [Finite ι] [Finite κ]
  (uZ : ι → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A) (nZ : κ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A)
  (tY : τ → ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rankAtPoint i)) A) (tZ : τ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A)
  (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (_htY : ∀ t, IsCM dY dY (tY t))
  (htZ : ∀ t, IsCM dZ dZ (tZ t)),
  (∀ i, dY (i + 1) * dY i = 0) → (∀ i, dZ (i + 1) * dZ i = 0) →
  (∃ m0, ∀ i, m0 < i → rankAtPoint i = 0 ∧ rkZ i = 0) →
  (∀ a : A, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : A, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
  (∀ (m : ℕ) (a : A), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) → (∀ m, Finite (A ⧸ I m)) →
  (∀ s : ℕ → A, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
  (∀ x y : (ι ⊕ κ) ⊕ τ, ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
    (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) →
  (∀ m, ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) (A ⧸ I m))
      (hF : IsCM (fun i => (dY i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m))) F),
    (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
      LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap ((huZ j).map (Ideal.Quotient.mk (I m))) i)) ⊓
        ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap ((hnZ k).map (Ideal.Quotient.mk (I m))) i)) ∧
    ∀ t, MatrixFamiliesHomotopic (fun i => (dY i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
      (fun i => F i * (tY t i).map (Ideal.Quotient.mk (I m))) (fun i => (tZ t i).map (Ideal.Quotient.mk (I m)) * F i)) →
  ∀ i, ∃ g : (Fin (rankAtPoint i) → Ql B.p) →ₗ[Ql B.p] MatrixComplexCohomology (fun i => (dZ i).map A.subtype) i,
    (∀ x ∈ Cy (fun i => (dY i).map A.subtype) i, g x = 0 ↔ x ∈ Bd (fun i => (dY i).map A.subtype) i) ∧
    (Cy (fun i => (dY i).map A.subtype) i).map g =
      (⨅ j, unitPart (B := B) (cohomologyMapOfChainMap ((huZ j).map A.subtype) i)) ⊓
        ⨅ k, nilPart (B := B) (cohomologyMapOfChainMap ((hnZ k).map A.subtype) i) ∧
    ∀ t, ∀ x ∈ Cy (fun i => (dY i).map A.subtype) i,
      g ((tY t i).map A.subtype *ᵥ x) = cohomologyMapOfChainMap ((htZ t).map A.subtype) i (g x)

def Core : Prop := ∀ (B : Base) (A : Subring (Ql B.p)) (I : ℕ → Ideal A) (rankAtPoint rkZ : ℕ → ℕ)
  (dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) A) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A)
  (ι κ τ : Type) [Finite ι] [Finite κ] (uZ : ι → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A) (nZ : κ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A)
  (tY : τ → ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rankAtPoint i)) A) (tZ : τ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A)
  (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (_htY : ∀ t, IsCM dY dY (tY t))
  (_htZ : ∀ t, IsCM dZ dZ (tZ t)),
  (∀ i, dY (i + 1) * dY i = 0) → (∀ i, dZ (i + 1) * dZ i = 0) →
  (∃ m0, ∀ i, m0 < i → rankAtPoint i = 0 ∧ rkZ i = 0) →
  (∀ a : A, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : A, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
  (∀ (m : ℕ) (a : A), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) → (∀ m, Finite (A ⧸ I m)) →
  (∀ s : ℕ → A, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
  (∀ x y : (ι ⊕ κ) ⊕ τ, ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
    (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) →
  (∀ m, ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) (A ⧸ I m))
      (hF : IsCM (fun i => (dY i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m))) F),
    (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
      LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap ((huZ j).map (Ideal.Quotient.mk (I m))) i)) ⊓
        ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap ((hnZ k).map (Ideal.Quotient.mk (I m))) i)) ∧
    ∀ t, MatrixFamiliesHomotopic (fun i => (dY i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
      (fun i => F i * (tY t i).map (Ideal.Quotient.mk (I m))) (fun i => (tZ t i).map (Ideal.Quotient.mk (I m)) * F i)) →
  ∃ (G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) A) (hG : IsCM dY dZ G),
    (∀ i, Function.Injective (cohomologyMapOfChainMap (hG.map A.subtype) i) ∧
      LinearMap.range (cohomologyMapOfChainMap (hG.map A.subtype) i) =
        (⨅ j, unitPart (B := B) (cohomologyMapOfChainMap ((huZ j).map A.subtype) i)) ⊓
          ⨅ k, nilPart (B := B) (cohomologyMapOfChainMap ((hnZ k).map A.subtype) i)) ∧
    ∀ t m, MatrixFamiliesHomotopic (fun i => (dY i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
      (fun i => (G i * tY t i).map (Ideal.Quotient.mk (I m))) (fun i => (tZ t i * G i).map (Ideal.Quotient.mk (I m)))
def FiniteFamilyLimitIsoReduction : Prop := Core → LimIsoF
def FibreComparisonOfFiniteModel : Prop := ImageRingIsIntegral → PreimageIdealsOpen → FinModelO → LimIsoF → FibreComparisonOfOperators
end ArtinGalois.Fam
