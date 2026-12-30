import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.MatrixComplexes
set_option autoImplicit false
open CategoryTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.KonigInverseSystem

variable {R : Type} [CommRing R]

theorem ff {𝔞 𝔟 𝔠 : Ideal R} (h1 : 𝔞 ≤ 𝔟) (h2 : 𝔟 ≤ 𝔠) (h3 : 𝔞 ≤ 𝔠) (x : R ⧸ 𝔞) :
    Ideal.Quotient.factor h2 (Ideal.Quotient.factor h1 x) = Ideal.Quotient.factor h3 x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [Ideal.Quotient.factor_mk]

def IsMatrixReduction {𝔞 𝔟 : Ideal R} (h : 𝔞 ≤ 𝔟) {r s : ℕ}
    (L' : (Fin r → R ⧸ 𝔟) →ₗ[R ⧸ 𝔟] (Fin s → R ⧸ 𝔟)) (L : (Fin r → R ⧸ 𝔞) →ₗ[R ⧸ 𝔞] (Fin s → R ⧸ 𝔞)) : Prop :=
  LinearMap.toMatrix' L' = (LinearMap.toMatrix' L).map (Ideal.Quotient.factor h)

variable {𝔞 𝔟 : Ideal R} {h : 𝔞 ≤ 𝔟} {r s t : ℕ}

theorem isMatrixReduction_of_pointwise {L' : (Fin r → R ⧸ 𝔟) →ₗ[R ⧸ 𝔟] (Fin s → R ⧸ 𝔟)} {L : (Fin r → R ⧸ 𝔞) →ₗ[R ⧸ 𝔞] (Fin s → R ⧸ 𝔞)}
    (H : ∀ x' x, (∀ i, x' i = Ideal.Quotient.factor h (x i)) → ∀ l, L' x' l = Ideal.Quotient.factor h (L x l)) :
    IsMatrixReduction h L' L := by
  unfold IsMatrixReduction
  ext l i
  rw [Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  apply H
  intro m
  by_cases hm : m = i
  · subst hm; simp
  · simp [hm]

theorem pointwise_of_isMatrixReduction {L' : (Fin r → R ⧸ 𝔟) →ₗ[R ⧸ 𝔟] (Fin s → R ⧸ 𝔟)} {L : (Fin r → R ⧸ 𝔞) →ₗ[R ⧸ 𝔞] (Fin s → R ⧸ 𝔞)}
    (H : IsMatrixReduction h L' L) : ∀ x' x, (∀ i, x' i = Ideal.Quotient.factor h (x i)) →
      ∀ l, L' x' l = Ideal.Quotient.factor h (L x l) := by
  intro x' x hx l
  have e1 : L' x' = (LinearMap.toMatrix' L') *ᵥ x' := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have e2 : L x = (LinearMap.toMatrix' L) *ᵥ x := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hx' : x' = Ideal.Quotient.factor h ∘ x := funext hx
  rw [e1, e2, RingHom.map_mulVec, H, hx']

theorem isMatrixReduction_comp {A' : (Fin r → R ⧸ 𝔟) →ₗ[R ⧸ 𝔟] (Fin s → R ⧸ 𝔟)} {A : (Fin r → R ⧸ 𝔞) →ₗ[R ⧸ 𝔞] (Fin s → R ⧸ 𝔞)}
    {B' : (Fin s → R ⧸ 𝔟) →ₗ[R ⧸ 𝔟] (Fin t → R ⧸ 𝔟)} {B : (Fin s → R ⧸ 𝔞) →ₗ[R ⧸ 𝔞] (Fin t → R ⧸ 𝔞)}
    (hA : IsMatrixReduction h A' A) (hB : IsMatrixReduction h B' B) : IsMatrixReduction h (B' ∘ₗ A') (B ∘ₗ A) := by
  unfold IsMatrixReduction at *
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, hA, hB, Matrix.map_mul]

theorem isMatrixReduction_add {A' B' : (Fin r → R ⧸ 𝔟) →ₗ[R ⧸ 𝔟] (Fin s → R ⧸ 𝔟)} {A B : (Fin r → R ⧸ 𝔞) →ₗ[R ⧸ 𝔞] (Fin s → R ⧸ 𝔞)}
    (hA : IsMatrixReduction h A' A) (hB : IsMatrixReduction h B' B) : IsMatrixReduction h (A' + B') (A + B) := by
  unfold IsMatrixReduction at *
  rw [map_add, map_add, hA, hB, Matrix.map_add _ (map_add _)]

theorem isMatrixReduction_zero : IsMatrixReduction h (0 : (Fin r → R ⧸ 𝔟) →ₗ[R ⧸ 𝔟] (Fin s → R ⧸ 𝔟)) 0 := by
  unfold IsMatrixReduction
  rw [map_zero, map_zero, Matrix.map_zero _ (map_zero _)]

theorem isMatrixReduction_mulVecLin {R1 : Type} [CommRing R1] (M : Matrix (Fin s) (Fin r) R1) (φ : R1 →+* R ⧸ 𝔞) (φ' : R1 →+* R ⧸ 𝔟)
    (hφ : ∀ x, φ' x = Ideal.Quotient.factor h (φ x)) : IsMatrixReduction h (M.map φ').mulVecLin (M.map φ).mulVecLin := by
  unfold IsMatrixReduction
  rw [← Matrix.toLin'_apply', ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin',
    Matrix.map_map]
  ext a b
  simp [hφ]

section lim
variable (I : ℕ → Ideal R) (I0 : Ideal R) (h0 : ∀ k, I0 ≤ I k) (hs : ∀ k, I (k + 1) ≤ I k)
  (hL : ∀ a : ∀ k, R ⧸ I k, (∀ k, Ideal.Quotient.factor (hs k) (a (k + 1)) = a k) →
    ∃! x : R ⧸ I0, ∀ k, Ideal.Quotient.factor (h0 k) x = a k)
include hL

theorem eq_of_forall_isMatrixReduction (Lk : ∀ k, (Fin r → R ⧸ I k) →ₗ[R ⧸ I k] (Fin s → R ⧸ I k))
    (L1 L2 : (Fin r → R ⧸ I0) →ₗ[R ⧸ I0] (Fin s → R ⧸ I0)) (h1 : ∀ k, IsMatrixReduction (h0 k) (Lk k) L1)
    (h2 : ∀ k, IsMatrixReduction (h0 k) (Lk k) L2) : L1 = L2 := by
  apply LinearMap.toMatrix'.injective
  ext l i
  have hu := hL (fun k => Ideal.Quotient.factor (h0 k) (LinearMap.toMatrix' L1 l i)) (fun k => ff _ _ _ _)
  apply hu.unique
  · intro k; rfl
  · intro k
    have a1 := congrFun (congrFun (h1 k) l) i
    have a2 := congrFun (congrFun (h2 k) l) i
    simp only [Matrix.map_apply] at a1 a2
    rw [← a2, a1]

theorem exists_lift_isMatrixReduction (Lk : ∀ k, (Fin r → R ⧸ I k) →ₗ[R ⧸ I k] (Fin s → R ⧸ I k))
    (hk : ∀ k, IsMatrixReduction (hs k) (Lk k) (Lk (k + 1))) :
    ∃ L0 : (Fin r → R ⧸ I0) →ₗ[R ⧸ I0] (Fin s → R ⧸ I0), ∀ k, IsMatrixReduction (h0 k) (Lk k) L0 := by
  have ex : ∀ l i, ∃ x : R ⧸ I0, ∀ k, Ideal.Quotient.factor (h0 k) x = LinearMap.toMatrix' (Lk k) l i := by
    intro l i
    refine (hL (fun k => LinearMap.toMatrix' (Lk k) l i) (fun k => ?_)).exists
    have := congrFun (congrFun (hk k) l) i
    simp only [Matrix.map_apply] at this
    exact this.symm
  choose x hx using ex
  refine ⟨Matrix.toLin' (Matrix.of x), fun k => ?_⟩
  unfold IsMatrixReduction
  rw [LinearMap.toMatrix'_toLin']
  ext l i
  simp [hx]
end lim

theorem konig_seq (S : ℕ → Type) [∀ k, Finite (S k)] [∀ k, Nonempty (S k)] (φ : ∀ k, S (k + 1) → S k) :
    ∃ σ : ∀ k, S k, ∀ k, φ k (σ (k + 1)) = σ k := by
  let G : ℕᵒᵖ ⥤ Type := Functor.ofOpSequence (C := Type) (X := S) (fun k => TypeCat.ofHom (φ k))
  have : ∀ j : ℕᵒᵖ, Finite (G.obj j) := fun j => (inferInstance : Finite (S j.unop))
  have : ∀ j : ℕᵒᵖ, Nonempty (G.obj j) := fun j => (inferInstance : Nonempty (S j.unop))
  obtain ⟨σ, hσ⟩ := nonempty_sections_of_finite_inverse_system G
  refine ⟨fun k => σ (Opposite.op k), fun k => ?_⟩
  have := hσ (homOfLE (Nat.le_add_right k 1)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at this
  exact this

end ArtinGaloisProofs.KonigInverseSystem
