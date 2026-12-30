import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.InjectiveChainMap
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.HomotopyLift
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompleteRingCompactness
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem matrixFamiliesHomotopic_map₂ {A R : Type} [CommRing A] [CommRing R] {rankAtPoint rkZ : ℕ → ℕ}
    {dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) A} {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A}
    {P Q : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) A} (h : MatrixFamiliesHomotopic dY dZ P Q) (φ : A →+* R) :
    MatrixFamiliesHomotopic (fun i => (dY i).map φ) (fun i => (dZ i).map φ) (fun i => (P i).map φ) (fun i => (Q i).map φ) := by
  obtain ⟨h, h0, hs⟩ := h
  refine ⟨fun i => (h i).map φ, ?_, fun i => ?_⟩
  · simp only
    rw [← Matrix.map_sub _ (map_sub φ), h0, Matrix.map_mul]
  · simp only
    rw [← Matrix.map_sub _ (map_sub φ), hs i, Matrix.map_add _ (map_add φ), Matrix.map_mul, Matrix.map_mul]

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

theorem limIsoF_of_core (hC : Core) : LimIsoF := by
  unfold LimIsoF
  intro B A I rankAtPoint rkZ dY dZ ι κ τ _ _ uZ nZ tY tZ huZ hnZ htY htZ hdY hdZ hb hn1 hunit hI hfin hcomp hcm hlev i
  obtain ⟨G, hG, hrat, hht⟩ :=
    hC B A I rankAtPoint rkZ dY dZ ι κ τ uZ nZ tY tZ huZ hnZ htY htZ hdY hdZ hb hn1 hunit hI hfin hcomp hcm hlev
  have hp1 : ‖((B.p : ℕ) : Ql B.p)‖ < 1 := by
    have e : ((B.p : ℕ) : Ql B.p) = (((B.p : ℕ) : ℚ_[B.p]) : Ql B.p) := by
      exact (map_natCast _ _).symm
    rw [e, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have hp0 : 0 ≤ ‖((B.p : ℕ) : Ql B.p)‖ := norm_nonneg _
  have hmono : ∀ m, I (m + 1) ≤ I m := fun m a ha => by
    rw [hI] at ha ⊢
    exact ha.trans (pow_le_pow_of_le_one hp0 hp1.le (Nat.le_succ m))
  have hsep : ∀ a : A, (∀ m, a ∈ I m) → a = 0 := fun a ha => by
    have hle : ‖(a : Ql B.p)‖ ≤ 0 :=
      ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1)
        (Filter.Eventually.of_forall fun m => (hI m a).mp (ha m))
    have : (a : Ql B.p) = 0 := norm_le_zero_iff.mp hle
    exact Subtype.ext this
  obtain ⟨m0, hm0⟩ := hb
  have hA : ∀ t, MatrixFamiliesHomotopic dY dZ (fun i => G i * tY t i) (fun i => tZ t i * G i) := fun t =>
    matrixFamiliesHomotopic_of_forall_quotient₂ I hmono hfin hcomp hsep m0 hm0 dY dZ _ _ (fun m => hht t m)
  refine assemble (hG.map A.subtype) i _ (hrat i).1 (hrat i).2 (fun t i => (tY t i).map A.subtype)
    (fun t i => (tZ t i).map A.subtype) (fun t => (htY t).map A.subtype) (fun t => (htZ t).map A.subtype)
    (fun t => ?_)
  have := matrixFamiliesHomotopic_map₂ (hA t) A.subtype
  simpa only [Matrix.map_mul] using this

end ArtinGaloisProofs.CompleteRingCompactness
