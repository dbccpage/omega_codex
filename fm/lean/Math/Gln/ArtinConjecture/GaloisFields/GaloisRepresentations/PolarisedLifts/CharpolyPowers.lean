import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.DeformationType
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.PolarisedExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.LimitLift

set_option autoImplicit false

open ArtinGalois.Lift Polynomial
open scoped Classical

noncomputable section

namespace ArtinGaloisProofs.PolarizedExtensionReduction

section ext

variable {Γ : Type} [Group Γ] {N : ℕ} {R : Type} [CommRing R]

def ext (η : Γ → ℤˣ) (c : Γ) (σ : Γ → GL (Fin N) R) (X : GL (Fin N) R) (g : Γ) : GL (Fin N) R :=
  if η g = 1 then σ g else σ (g * c) * X

theorem GHom_ext_of_conj {η : Γ → ℤˣ} {H : Subgroup Γ} {c : Γ} {σ : Γ → GL (Fin N) R} {X : GL (Fin N) R}
    (hη : ∀ a ∈ H, ∀ b ∈ H, η (a * b) = η a * η b) (hc : c ∈ H) (hηc : η c = -1) (hcc : c * c = 1)
    (hσ : ∀ a ∈ H, ∀ b ∈ H, η a = 1 → η b = 1 → σ (a * b) = σ a * σ b)
    (hX : X * inverseTranspose₆ X = 1)
    (hconj : ∀ h ∈ H, η h = 1 → σ (c * h * c) = X * inverseTranspose₆ (σ h) * X⁻¹) :
    IsTwistedGroupHom η H (ext η c σ X) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hXi : X⁻¹ = inverseTranspose₆ X := inv_eq_of_mul_eq_one_right hX
  intro a ha b hb
  have hab := hη a ha b hb
  have hac := mul_mem ha hc
  have hbc := mul_mem hb hc
  have hac1 := hη a ha c hc
  have hbc1 := hη b hb c hc
  rcases Int.units_eq_one_or (η a) with h1 | h1 <;> rcases Int.units_eq_one_or (η b) with h2 | h2
  · simp [ext, th, hab, h1, h2, hσ a ha b hb h1 h2]
  · have h3 : η (b * c) = 1 := by rw [hbc1, h2, hηc]; simp
    simp only [ext, th, hab, h1, h2, one_mul, if_neg hne, if_true]
    rw [mul_assoc a b c, hσ a ha _ hbc h1 h3, mul_assoc]
  · have h3 : η (a * c) = 1 := by rw [hac1, h1, hηc]; simp
    have h4 : η (c * b * c) = 1 := by
      rw [hη _ (mul_mem hc hb) c hc, hη c hc b hb, hηc, h2]; simp
    have e : a * b * c = a * c * (c * b * c) := by
      rw [show a * c * (c * b * c) = a * (c * c) * b * c from by group, hcc, mul_one]
    simp only [ext, th, hab, h1, h2, mul_one, if_neg hne, if_true]
    rw [e, hσ _ hac _ (mul_mem (mul_mem hc hb) hc) h3 h4, hconj b hb h2]
    group
  · have h3 : η (a * c) = 1 := by rw [hac1, h1, hηc]; simp
    have h4 : η (c * (b * c) * c) = 1 := by
      rw [hη _ (mul_mem hc hbc) c hc, hη c hc _ hbc, hηc, hbc1, h2, hηc]; simp
    have h5 : η (b * c) = 1 := by rw [hbc1, h2, hηc]; simp
    have e : a * b = a * c * (c * (b * c) * c) := by
      rw [show a * c * (c * (b * c) * c) = a * (c * c) * b * (c * c) from by group, hcc, mul_one, mul_one]
    simp only [ext, th, hab, h1, h2, if_neg hne, show (-1 : ℤˣ) * -1 = 1 from by decide, if_true]
    rw [e, hσ _ hac _ (mul_mem (mul_mem hc hbc) hc) h3 h4, hconj _ hbc h5, hXi,
      ArtinGaloisProofs.PolarisedRepresentationExtension.invTranspose_mul₁₀]
    simp only [mul_assoc]

end ext

section charpoly

variable {R : Type} [CommRing R]

theorem det_linear {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (a : R) :
    (aeval M (X - C a : R[X])).det = (-1) ^ n * M.charpoly.eval a := by
  rw [Matrix.eval_charpoly, map_sub, aeval_X, aeval_C]
  show (M - Matrix.scalar (Fin n) a).det = _
  rw [← neg_sub (Matrix.scalar (Fin n) a) M, Matrix.det_neg, Fintype.card_fin]

theorem charpoly_pow_of_split {n : ℕ} {M N : Matrix (Fin n) (Fin n) R} (h : M.charpoly = N.charpoly)
    {f : ℕ} (hf : 0 < f) (a : Fin f → R[X])
    (ha : (X ^ f - C ((X : R[X]) ^ f) : R[X][X]) = ∏ i, (X - C (a i))) :
    (M ^ f).charpoly = (N ^ f).charpoly := by
  have key : ∀ M : Matrix (Fin n) (Fin n) R, expand R f (M ^ f).charpoly
      = (-1) ^ n * ∏ i, ((-1) ^ n * (M.map (C : R →+* R[X])).charpoly.eval (a i)) := by
    intro M
    have e1 : expand R f (M ^ f).charpoly =
        ((-1 : R[X]) ^ n) * (aeval (M.map (C : R →+* R[X])) (X ^ f - C ((X : R[X]) ^ f) : R[X][X])).det := by
      rw [Matrix.charpoly, AlgHom.map_det, map_sub, map_pow, aeval_X, aeval_C,
        ← neg_sub (algebraMap R[X] (Matrix (Fin n) (Fin n) R[X]) (X ^ f)), Matrix.det_neg, Fintype.card_fin,
        ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      congr 1
      refine Matrix.ext fun i j => ?_
      rw [← Matrix.map_pow]
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.charmatrix_apply,
        Matrix.algebraMap_matrix_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [e1, ha]
    let φ : R[X][X] →* R[X] :=
      Matrix.detMonoidHom.comp ((aeval (M.map (C : R →+* R[X]))).toRingHom.toMonoidHom)
    have hφ : ∀ g, φ g = (aeval (M.map (C : R →+* R[X])) g).det := fun g => rfl
    rw [← hφ, map_prod]
    simp only [hφ, det_linear]
  apply expand_injective hf
  show expand R f _ = expand R f _
  rw [key, key, Matrix.charpoly_map, Matrix.charpoly_map, h]

end charpoly

theorem charpoly_pow_congr {K A : Type} [Field K] [CharZero K] [CommRing A] [Nontrivial A] [Algebra K A]
    {n m : ℕ} {M : Matrix (Fin n) (Fin n) A} {N : Matrix (Fin m) (Fin m) A}
    (h : M.charpoly = N.charpoly) (f : ℕ) : (M ^ f).charpoly = (N ^ f).charpoly := by
  have hnm : n = m := by
    have := congrArg Polynomial.natDegree h
    simpa using this
  subst hnm
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp
  let L := AlgebraicClosure K
  have : NeZero f := ⟨hf.ne'⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : L, IsPrimitiveRoot ζ f := HasEnoughRootsOfUnity.exists_primitiveRoot L f
  let S := TensorProduct K A L
  let ι : A →+* S := Algebra.TensorProduct.includeLeftRingHom
  have hι : Function.Injective ι :=
    Algebra.TensorProduct.includeLeft_injective (S := K) (RingHom.injective (algebraMap K L))
  let j : L →+* S := (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := L)).toRingHom
  have hD : (X ^ f - C ((X : L[X]) ^ f) : L[X][X]) = ∏ i : Fin f, (X - C (C ζ ^ (i : ℕ) * (X : L[X]))) := by
    have hz : IsPrimitiveRoot (C ζ : L[X]) f := hζ.map_of_injective C_injective
    rw [X_pow_sub_C_eq_prod hz hf rfl, Finset.prod_range]
  have hS := congrArg (Polynomial.map (Polynomial.mapRingHom j)) hD
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_prod,
    map_pow, map_mul, coe_mapRingHom] at hS
  have h2 := charpoly_pow_of_split (R := S) (M := M.map ι) (N := N.map ι)
    (by rw [Matrix.charpoly_map, Matrix.charpoly_map, h]) hf (fun i => (C (j ζ)) ^ (i : ℕ) * X)
    (by simpa using hS)
  rw [← Matrix.map_pow, ← Matrix.map_pow, Matrix.charpoly_map, Matrix.charpoly_map] at h2
  exact Polynomial.map_injective ι hι h2

end ArtinGaloisProofs.PolarizedExtensionReduction
