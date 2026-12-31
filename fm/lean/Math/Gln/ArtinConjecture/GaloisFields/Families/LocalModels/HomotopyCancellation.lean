import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.CochainProjection
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.MatrixHomotopies
import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.UniquenessAndRelations
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalModelRelations
open ArtinGaloisProofs.CochainHomotopyLifting

variable {R : Type} [CommRing R]

section cat
variable {P X : CochainComplex (ModuleCat.{0} R) ℕ} {f : P ⟶ X} {g : X ⟶ P}

theorem cancel (hg : Hq (f ≫ g) (𝟙 P)) {a b : P ⟶ P} {Φ : X ⟶ X} (ha : Hq (a ≫ f) (f ≫ Φ))
    (hb : Hq (b ≫ f) (f ≫ Φ)) : Hq a b := by
  have h1 : Hq ((a ≫ f) ≫ g) a := by simpa using hg.whiskerL a
  have h2 : Hq ((b ≫ f) ≫ g) b := by simpa using hg.whiskerL b
  exact h1.symm.trans (((ha.trans hb.symm).whiskerR g).trans h2)

theorem inter_comp {a b : P ⟶ P} {A A' : X ⟶ X} (ha : Hq (a ≫ f) (f ≫ A)) (hb : Hq (b ≫ f) (f ≫ A')) :
    Hq ((a ≫ b) ≫ f) (f ≫ (A ≫ A')) := by
  have h1 := hb.whiskerL a
  have h2 := ha.whiskerR A'
  simp only [Category.assoc] at h1 h2 ⊢
  exact h1.trans h2
end cat

section mat
variable {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} (hd : ∀ i, d (i + 1) * d i = 0)

theorem differential_matrixComplex_eq_mulVec (i : ℕ) (x : Fin (rk i) → R) : dd (toCC rk d hd) i (i + 1) x = d i *ᵥ x := by
  simp only [dd, toCC, CochainComplex.of_d]
  rfl

theorem chainHomotopic_of_homotopic_matrixHom {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ht : IsChain d t) (ht' : IsChain d t')
    (h : Hq (toCCHom rk d hd t ht) (toCCHom rk d hd t' ht')) : ChainHomotopic d t t' := by
  obtain ⟨H, hH⟩ := h
  let L : ∀ i, (Fin (rk (i + 1)) → R) →ₗ[R] (Fin (rk i) → R) := fun i => H (i + 1)
  refine ⟨fun i => LinearMap.toMatrix' (L i), ?_, fun i => ?_⟩
  · refine Matrix.ext_of_mulVec_single fun k => ?_
    generalize (Pi.single k (1 : R) : Fin (rk 0) → R) = x
    have e : t 0 *ᵥ x - t' 0 *ᵥ x = L 0 (d 0 *ᵥ x) := by
      have h0 := hH 0 x
      have hz : ∀ y, dd (toCC rk d hd) (0 - 1) 0 y = 0 := fun y => d_self _ y
      erw [hz, zero_add, differential_matrixComplex_eq_mulVec hd] at h0
      exact h0
    rw [Matrix.sub_mulVec, e, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  · refine Matrix.ext_of_mulVec_single fun k => ?_
    generalize (Pi.single k (1 : R) : Fin (rk (i + 1)) → R) = x
    have e : t (i + 1) *ᵥ x - t' (i + 1) *ᵥ x = d i *ᵥ L i x + L (i + 1) (d (i + 1) *ᵥ x) := by
      have h0 := hH (i + 1) x
      erw [differential_matrixComplex_eq_mulVec hd, differential_matrixComplex_eq_mulVec hd] at h0
      exact h0
    rw [Matrix.sub_mulVec, e, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]

theorem chain_mul {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ht : IsChain d t) (ht' : IsChain d t') :
    IsChain d (fun i => t i * t' i) := fun i => by
  rw [← Matrix.mul_assoc, ht i, Matrix.mul_assoc, ht' i, ← Matrix.mul_assoc]

theorem chain_one : IsChain d (1 : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) := fun i => by
  simp

theorem hom_mul {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ht : IsChain d t) (ht' : IsChain d t') :
    toCCHom rk d hd (fun i => t i * t' i) (chain_mul ht ht') = toCCHom rk d hd t' ht' ≫ toCCHom rk d hd t ht := by
  ext i x
  exact (Matrix.mulVec_mulVec (x : Fin (rk i) → R) (t i) (t' i)).symm

theorem hom_one : toCCHom rk d hd 1 (chain_one (d := d)) = 𝟙 _ := by
  ext i x
  exact Matrix.one_mulVec (x : Fin (rk i) → R)
end mat

theorem nice_loc (P : MinimalMatrixComplex R) {m : ℕ} (hm : ∀ i, m < i → P.rk i = 0) : Nice (toCC P.rk P.d P.dd) m := by
  refine ⟨fun j => ?_, fun j hj x => ?_⟩
  · change Module.Projective R (Fin (P.rk j) → R)
    infer_instance
  · funext a
    exact absurd (lt_of_lt_of_eq a.2 (hm j hj)) (Nat.not_lt_zero _)

end ArtinGaloisProofs.LocalModelRelations
