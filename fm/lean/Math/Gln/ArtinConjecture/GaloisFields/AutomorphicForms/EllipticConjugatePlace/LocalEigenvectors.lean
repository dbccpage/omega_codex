import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.ConjugateTransposeCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.EllipticFormTranslates

section chr
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (rc : R' ≃+* R)

def negTransportAddChar (ψ₀ : AddChar R ℂ) : AddChar R' ℂ := ψ₀.compAddMonoidHom (-(rc.toRingHom.toAddMonoidHom))

def reverseTransposeTransport (β : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R' := (β.map rc.symm)ᵀ.submatrix Fin.rev Fin.rev

theorem negTransportAddChar_apply (ψ₀ : AddChar R ℂ) (x : R') : negTransportAddChar rc ψ₀ x = ψ₀ (-(rc x)) := rfl

theorem chr_eq (ψ₀ : AddChar R ℂ) (β : Matrix (Fin n) (Fin n) R) (S : Matrix (Fin n) (Fin n) R') :
    ψ₀ (Matrix.trace (β * (-(Sᵀ.submatrix Fin.rev Fin.rev)).map rc)) = negTransportAddChar rc ψ₀ (Matrix.trace (reverseTransposeTransport rc β * S)) := by
  rw [negTransportAddChar_apply]
  congr 1
  have h1 : (-(Sᵀ.submatrix Fin.rev Fin.rev)).map rc = -((S.map rc)ᵀ.submatrix Fin.rev Fin.rev) := by
    refine Matrix.ext fun i j => ?_
    simp
  have h2 : rc (Matrix.trace (reverseTransposeTransport rc β * S)) = Matrix.trace ((reverseTransposeTransport rc β).map rc * S.map rc) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  have h3 : (reverseTransposeTransport rc β).map rc = βᵀ.submatrix Fin.rev Fin.rev := by
    refine Matrix.ext fun i j => ?_
    simp [reverseTransposeTransport]
  rw [h1, Matrix.mul_neg, Matrix.trace_neg, h2, h3, tr_rev]

theorem irreducible_charpoly_reverseTransposeTransport {β : Matrix (Fin n) (Fin n) R} (h : Irreducible β.charpoly) : Irreducible (reverseTransposeTransport rc β).charpoly := by
  have e : reverseTransposeTransport rc β = Matrix.reindex Fin.revPerm Fin.revPerm (β.map rc.symm)ᵀ := by
    refine Matrix.ext fun i j => ?_
    simp [reverseTransposeTransport, Matrix.reindex_apply]
  rw [e, Matrix.charpoly_reindex, Matrix.charpoly_transpose]
  have e2 : (β.map rc.symm).charpoly = Polynomial.mapEquiv rc.symm β.charpoly := by
    rw [Polynomial.mapEquiv_apply]
    exact Matrix.charpoly_map β rc.symm.toRingHom
  rw [e2]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv rc.symm).toMulEquiv).2 h

theorem negTransportAddChar_ne_one {ψ₀ : AddChar R ℂ} (h : ψ₀ ≠ 1) : negTransportAddChar rc ψ₀ ≠ 1 := by
  intro h1
  apply h
  ext x
  have := congrArg (fun χ : AddChar R' ℂ => χ (-(rc.symm x))) h1
  simpa [negTransportAddChar_apply] using this
end chr

section rep
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem eig_of_ann {v : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {y : ρ.Y} (hA : RamanujanSelberg.Ann φ v ρ y)
    {h : GL (Fin n) (v.adicCompletion K)} {c : ℂ} (he : ∀ x, φ (x * RamanujanSelberg.finitePlaceEmbedding v h) = c * φ x) : ρ.π h y = c • y := by
  have key := hA Bool (fun b => if b then 1 else -c) (fun b => if b then h else 1) (by
    intro x
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, map_one, mul_one, one_mul]
    rw [he x]; ring)
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, map_one, one_smul, Module.End.one_apply, neg_smul] at key
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact key)

end rep
end ArtinGaloisProofs.EllipticFormTranslates
