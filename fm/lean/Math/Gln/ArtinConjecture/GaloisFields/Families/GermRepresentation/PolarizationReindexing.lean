import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.ConjugateSequences
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.GermPolarization

theorem lift_polarized_of_determinant {p : ℕ} [Fact p.Prime] {D : ArtinSoluble.R.Setting p} {Y : ArtinSoluble.R.Family D}
    {ρ : ArtinSoluble.Det D.GK (ZMod p) Y.𝕋} (hD : ArtinSoluble.R.ArtinianLocalPointsProperty Y ρ) {A κ : Type} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra Y.𝕋 A] [Field κ] (π : A →+* κ) (j : Y.O →+* κ)
    (hs : Function.Surjective π) (hi : Function.Injective j) (hc : π.comp (algebraMap Y.𝕋 A) = j.comp Y.origin)
    (r : ArtinSoluble.MatRep D.GkF (ZMod p) A) (hseed : r.map π = Y.seed.map j)
    (hres : ρ.map (algebraMap Y.𝕋 A) = .of (r.res D.K_le_kF)) :
    ∀ γ ∈ D.F, γ ∉ D.E.E → ∃ Q : Matrix (ZMod p) (ZMod p) A, IsUnit Q ∧
      ∀ g g' : D.GkF, (g' : ArtinSoluble.𝔾 p) = γ * g * γ⁻¹ → r g' * Q = Q * (r g⁻¹)ᵀ := by
  obtain ⟨r₀, -, -, huniq, -, -, polarization_condition⟩ := hD A κ π j hs hi hc
  obtain ⟨P₀, hP₀u, -, hP₀⟩ := huniq r hseed hres
  intro γ hγF hγE
  obtain ⟨P₁, hP₁u, hP₁⟩ := polarization_condition γ hγF hγE
  refine ⟨P₀ * P₁ * P₀ᵀ, (hP₀u.mul hP₁u).mul ((Matrix.isUnit_transpose _).2 hP₀u), ?_⟩
  intro g g' hg
  have e1 := hP₁ g g' hg
  rw [ArtinSoluble.MatRep.dual_apply] at e1
  calc r g' * (P₀ * P₁ * P₀ᵀ) = (r g' * P₀) * P₁ * P₀ᵀ := by simp only [Matrix.mul_assoc]
    _ = P₀ * (r₀ g' * P₁) * P₀ᵀ := by rw [hP₀]; simp only [Matrix.mul_assoc]
    _ = P₀ * P₁ * (P₀ * r₀ g⁻¹)ᵀ := by rw [e1, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = P₀ * P₁ * P₀ᵀ * (r g⁻¹)ᵀ := by rw [← hP₀, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

theorem natCast_bij (p : ℕ) [Fact p.Prime] : Function.Bijective (fun a : Fin p => ((a : ℕ) : ZMod p)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => Fin.ext ?_, by simp [ZMod.card]⟩
  have := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] using this

theorem inv_val_eq {n : ℕ} {A : Type} [CommRing A] (u : GL (Fin n) A) (M : Matrix (Fin n) (Fin n) A)
    (h : u.val * M = 1) : (u⁻¹).val = M := by
  calc (u⁻¹).val = (u⁻¹).val * (u.val * M) := by rw [h, mul_one]
    _ = M := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem step {n : ℕ} {A : Type} [CommRing A] (P : GL (Fin n) A) (Qm Qi R' Ri : Matrix (Fin n) (Fin n) A)
    (hQ1 : Qm * Qi = 1) (hQ2 : Qi * Qm = 1) (u v : GL (Fin n) A) (hv : v.val = P.val * R' * (P⁻¹).val)
    (hu : (u⁻¹).val = P.val * Ri * (P⁻¹).val) (polarization_condition : R' * Qm = Qm * Riᵀ) :
    v = (P * (⟨Qm, Qi, hQ1, hQ2⟩ : GL (Fin n) A) * inverseTranspose₆ P⁻¹) * inverseTranspose₆ u *
      (P * (⟨Qm, Qi, hQ1, hQ2⟩ : GL (Fin n) A) * inverseTranspose₆ P⁻¹)⁻¹ := by
  have hR : R' = Qm * Riᵀ * Qi := by
    rw [← polarization_condition, Matrix.mul_assoc, hQ1, Matrix.mul_one]
  have hPT : ∀ X : Matrix (Fin n) (Fin n) A, X * P.valᵀ * (P⁻¹).valᵀ = X := by
    intro X; rw [Matrix.mul_assoc, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, Matrix.mul_one]
  apply Units.ext
  rw [hv, hR]
  simp only [mul_inv_rev, Units.val_mul]
  change _ = P.val * Qm * ((P⁻¹)⁻¹).valᵀ * ((u⁻¹).val)ᵀ * ((P⁻¹).valᵀ * (Qi * (P⁻¹).val))
  rw [inv_inv, hu]
  simp only [Matrix.transpose_mul, ← Matrix.mul_assoc, hPT]

def ix (p : ℕ) : Fin p → ZMod p := fun a => ((a : ℕ) : ZMod p)

theorem sub_mul' {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (M N : Matrix (ZMod p) (ZMod p) A) :
    (M * N).submatrix (ix p) (ix p) = M.submatrix (ix p) (ix p) * N.submatrix (ix p) (ix p) :=
  Matrix.submatrix_mul M N _ _ _ (natCast_bij p)

theorem sub_one' {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] :
    (1 : Matrix (ZMod p) (ZMod p) A).submatrix (ix p) (ix p) = 1 :=
  Matrix.submatrix_one _ (natCast_bij p).1

end ArtinGaloisProofs.GermPolarization
