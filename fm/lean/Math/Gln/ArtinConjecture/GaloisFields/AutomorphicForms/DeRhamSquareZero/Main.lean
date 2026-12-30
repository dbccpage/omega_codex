import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.AbstractSquareZero
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.DifferentialComparison
set_option autoImplicit false
noncomputable section
open scoped Classical

theorem ArtinGalois.HarmonicFormComparison.chevalleyEilenbergSqZeroLinear_holds : ArtinGalois.HarmonicFormComparison.ChevalleyEilenbergSqZeroLinear := by
  unfold ArtinGalois.HarmonicFormComparison.ChevalleyEilenbergSqZeroLinear
  intro L W _ _ _ _ b a hb hJ hA k ω η hη X
  have hce : ∀ (k : ℕ) (ω : L [⋀^Fin k]→ₗ[ℂ] W) (X : Fin (k + 1) → L),
      ArtinGalois.HarmonicFormComparison.chevalleyEilenbergValue (fun X Y => b X Y) (fun X => a X) k ω X =
        ArtinGaloisProofs.DeRhamDifferentialSquare.ce (fun X Y => b X Y) (fun X => a X) k ω X := by
    intro k ω X; cases k <;> rfl
  have hη' : η = ArtinGaloisProofs.DeRhamDifferentialSquare.dd b a k ω := by
    ext Y; rw [hη, hce, ArtinGaloisProofs.DeRhamDifferentialSquare.dd_apply_eq_chevalleyEilenberg b a hb]
  rw [hce, ← ArtinGaloisProofs.DeRhamDifferentialSquare.dd_apply_eq_chevalleyEilenberg b a hb, hη', ArtinGaloisProofs.DeRhamDifferentialSquare.differential_differential_eq_zero b a hb hJ hA]
  rfl

theorem ArtinGalois.HarmonicFormComparison.deRhamSqZeroOfLinearBracket_holds : ArtinGalois.HarmonicFormComparison.DeRhamSqZeroOfLinearBracket := by
  unfold ArtinGalois.HarmonicFormComparison.DeRhamSqZeroOfLinearBracket ArtinGalois.HarmonicFormComparison.DeRhamSqZero
  intro hAn hR hC B D j wt V _ _ σ ρi _ hext U Uw S _ d hce n v
  obtain ⟨hR1, hRa, hRs, hRZa, hRZs, hRb⟩ := hR D j σ ρi hext
  choose lz hlz using hR1
  have lzA : ∀ Z ℓ ℓ', lz Z (ℓ + ℓ') = lz Z ℓ + lz Z ℓ' := fun Z ℓ ℓ' =>
    LinearMap.ext fun w => by rw [LinearMap.add_apply, ← hlz, ← hlz, ← hlz, hRa]
  have lzS : ∀ Z (c : ℂ) ℓ, lz Z (c • ℓ) = c • lz Z ℓ := fun Z c ℓ =>
    LinearMap.ext fun w => by rw [LinearMap.smul_apply, ← hlz, ← hlz, hRs, smul_eq_mul]
  have lzAZ : ∀ Z Z' ℓ, lz (Z + Z') ℓ = lz Z ℓ + lz Z' ℓ := fun Z Z' ℓ =>
    LinearMap.ext fun w => by rw [LinearMap.add_apply, ← hlz, ← hlz, ← hlz, hRZa]
  have lzSZ : ∀ (c : ℂ) Z ℓ, lz (c • Z) ℓ = c • lz Z ℓ := fun c Z ℓ =>
    LinearMap.ext fun w => by rw [LinearMap.smul_apply, ← hlz, ← hlz, hRZs, smul_eq_mul]
  have lzB : ∀ X Y ℓ, lz Y (lz X ℓ) - lz X (lz Y ℓ) = lz (ArtinGalois.HarmonicFormComparison.complexLieBracket D X Y) ℓ := fun X Y ℓ =>
    LinearMap.ext fun w => by
      rw [LinearMap.sub_apply, ← hlz, ← hlz, ← hlz]
      exact hRb X Y ℓ (lz X ℓ) (lz Y ℓ) (hlz X ℓ) (hlz Y ℓ) w
  have key := ArtinGaloisProofs.DeRhamDifferentialSquare.tw_differential_eq_chevalleyEilenbergValue D j ρi U hAn lz lzA lzS lzAZ lzSZ hlz d hce
  have hk : ∀ X, ArtinGaloisProofs.DeRhamDifferentialSquare.tw D j ρi U (n + 1) (d n v) X = ArtinGalois.HarmonicFormComparison.chevalleyEilenbergValue (fun X Y => ArtinGaloisProofs.DeRhamDifferentialSquare.bracketBilinearMap D X Y)
      (fun X => ArtinGaloisProofs.DeRhamDifferentialSquare.aL D j hAn lz lzA lzS lzAZ lzSZ X) n (ArtinGaloisProofs.DeRhamDifferentialSquare.tw D j ρi U n v) X := key n v
  have hzero := @hC (ArtinGalois.HarmonicFormComparison.ComplexLieAlgebraCoordinates D) (ArtinGaloisProofs.DeRhamDifferentialSquare.LinearSmoothFunctions D j V) _ _ _ _ (ArtinGaloisProofs.DeRhamDifferentialSquare.bracketBilinearMap D)
    (ArtinGaloisProofs.DeRhamDifferentialSquare.aL D j hAn lz lzA lzS lzAZ lzSZ) (ArtinGaloisProofs.DeRhamDifferentialSquare.bracketBilinearMap_antisymm D)
    (ArtinGaloisProofs.DeRhamDifferentialSquare.bracketBilinearMap_jacobi D) (ArtinGaloisProofs.DeRhamDifferentialSquare.aL_commutator_eq_aL_brkL D j hAn lz lzA lzS lzAZ lzSZ lzB) n (ArtinGaloisProofs.DeRhamDifferentialSquare.tw D j ρi U n v)
    (ArtinGaloisProofs.DeRhamDifferentialSquare.tw D j ρi U (n + 1) (d n v)) hk
  apply Subtype.ext
  ext X x
  simp only [ZeroMemClass.coe_zero, AlternatingMap.zero_apply, Pi.zero_apply]
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  have h := congrArg (fun φ : ArtinGaloisProofs.DeRhamDifferentialSquare.LinearSmoothFunctions D j V => φ.1 ℓ x) ((key (n + 1) (d n v) X).trans (hzero X))
  simpa [ArtinGaloisProofs.DeRhamDifferentialSquare.tw_apply] using h
