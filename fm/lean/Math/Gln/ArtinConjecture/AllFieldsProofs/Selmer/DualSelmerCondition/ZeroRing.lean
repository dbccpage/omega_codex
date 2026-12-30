import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DualSelmerFiniteLayers
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.SquareZeroLiftDefects

theorem dualSelmerCondition_subsingleton {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R]
    [Subsingleton R] (S : F.Lev) (b : Base F n R) (S₀ : F.Lev) (u : R) : DualSelmerCondition S b S₀ u := by
  intro z _ _ _ _ _
  refine ⟨0, fun g M => ?_⟩
  have hM : ∀ M' : Mat n R, M' = 0 := fun M' => by ext i k; exact Subsingleton.elim _ _
  rw [hM (u • M)]
  simp

theorem base_rho {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R R' R'' : Type} [CommRing R]
    [CommRing R'] [CommRing R''] (P : Sol F n R) (φ : R →+* R') (ψ : R' →+* R'') (g : F.G) :
    ((Base.of (P.map φ)).map ψ).ρ g = (P.x g).map (ψ.comp φ) := by
  simp [Base.map, Base.of, Sol.map, Matrix.map_map]

theorem map_eq_map {n : ℕ} {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (J : C →+* B)
    (X : Mat n A) (Y : Mat n C) (h : ∀ i k, φ (X i k) = J (Y i k)) : X.map φ = Y.map J :=
  Matrix.ext fun i k => h i k

end ArtinAllFieldsProofs.DualSelmerFiniteLayers
