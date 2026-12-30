import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentTiling.MeasurePreserving
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentTiling
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces
open ArtinGaloisProofs.DiagonalConjugationMeasure

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

def AdelicOfRationalMatrix (γ : Matrix (Fin N) (Fin N) k) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) := γ.map (algebraMap k (RamanujanSelberg.Ad k))

theorem alg_inj : Function.Injective (algebraMap k (RamanujanSelberg.Ad k)) := NumberField.AdeleRing.algebraMap_injective (𝓞 k) k

theorem Mk_mul (γ δ : Matrix (Fin N) (Fin N) k) : AdelicOfRationalMatrix (γ * δ) = AdelicOfRationalMatrix γ * AdelicOfRationalMatrix δ := Matrix.map_mul

theorem Mk_one : AdelicOfRationalMatrix (1 : Matrix (Fin N) (Fin N) k) = 1 := Matrix.map_one _ (map_zero _) (map_one _)

theorem Mk_inj {γ δ : Matrix (Fin N) (Fin N) k} (h : AdelicOfRationalMatrix γ = AdelicOfRationalMatrix δ) : γ = δ := by
  exact Matrix.ext fun i j => alg_inj (congrFun (congrFun h i) j)

theorem sh_Mk {γ : Matrix (Fin N) (Fin N) k} (hγ : IsUnipotentSliceElement N r γ) : HasUnipotentSliceShape N r (AdelicOfRationalMatrix γ) := by
  refine ⟨fun i => by simp [AdelicOfRationalMatrix, hγ.1.1 i], fun i j hij hp => ?_⟩
  have : γ i j = 0 := by
    by_cases h1 : j < i
    · exact hγ.1.2 i j h1
    by_cases h2 : j.val < r
    · exact hγ.2.1 i j hij h2
    by_cases h3 : N - r ≤ i.val
    · exact hγ.2.2 i j hij h3
    exact absurd ⟨lt_of_le_of_ne (not_lt.1 h1) hij, h2, h3⟩ hp
  simp [AdelicOfRationalMatrix, this]

theorem rationalSlice_of_hasUnipotentSliceShape {γ : Matrix (Fin N) (Fin N) k} (h : HasUnipotentSliceShape N r (AdelicOfRationalMatrix γ)) : IsUnipotentSliceElement N r γ := by
  have z : ∀ i j, i ≠ j → ¬ IsCoordinatePosition N r i j → γ i j = 0 := fun i j hij hp => alg_inj (by
    rw [map_zero]; exact h.2 i j hij hp)
  refine ⟨⟨fun i => alg_inj (by rw [map_one]; exact h.1 i), fun i j hji => z i j (ne_of_gt hji) ?_⟩,
    fun i j hij hj => z i j hij ?_, fun i j hij hi => z i j hij ?_⟩
  · exact fun hp => lt_asymm hp.1 hji
  · exact fun hp => hp.2.1 hj
  · exact fun hp => hp.2.2 hi

theorem rationalSlice_inv {γ : Matrix (Fin N) (Fin N) k} (hγ : IsUnipotentSliceElement N r γ) : IsUnipotentSliceElement N r γ⁻¹ ∧ γ⁻¹ * γ = 1 ∧ γ * γ⁻¹ = 1 := by
  have hdet : γ.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j (h : j < i) => hγ.1.2 i j h)]
    exact Finset.prod_eq_one fun i _ => hγ.1.1 i
  have hu : IsUnit γ.det := by rw [hdet]; exact isUnit_one
  have h1 : γ⁻¹ * γ = 1 := Matrix.nonsing_inv_mul γ hu
  have h2 : γ * γ⁻¹ = 1 := Matrix.mul_nonsing_inv γ hu
  refine ⟨⟨ArtinGaloisProofs.LowerMinorVanishing.unitri_inv hγ.1 h1, fun i j hij hj => ?_, fun i j hij hi => ?_⟩, h1, h2⟩
  · have := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply, Finset.sum_eq_single j, hγ.1.1 j, mul_one, Matrix.one_apply_ne hij] at this
    · exact this
    · intro l _ hl; rw [hγ.2.1 l j hl hj, mul_zero]
    · simp
  · have := congrFun (congrFun h2 i) j
    rw [Matrix.mul_apply, Finset.sum_eq_single i, hγ.1.1 i, one_mul, Matrix.one_apply_ne hij] at this
    · exact this
    · intro l _ hl; rw [hγ.2.2 i l (Ne.symm hl) hi, zero_mul]
    · simp

theorem rationalPoint_val_eq_adelicOfRationalMatrix {γ : Matrix (Fin N) (Fin N) k} (hγ : IsUnipotentSliceElement N r γ) :
    ((gQ γ : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = AdelicOfRationalMatrix γ :=
  coe_unitOfMatrix_eq (AdelicOfRationalMatrix γ) (AdelicOfRationalMatrix γ⁻¹) (by rw [← Mk_mul, (rationalSlice_inv hγ).2.2, Mk_one]) (by rw [← Mk_mul, (rationalSlice_inv hγ).2.1, Mk_one])

def LeftMulCoordinateEquiv (γ : UnipotentSlicePoints k N r) : YCo k N r ≃ᵐ YCo k N r where
  toFun := Tm (AdelicOfRationalMatrix γ.1)
  invFun := Tm (AdelicOfRationalMatrix γ.1⁻¹)
  left_inv c := by
    show Tm _ (Tm _ c) = c
    rw [sliceTranslation_sliceTranslation (sh_Mk γ.2), ← Mk_mul, (rationalSlice_inv γ.2).2.1, Mk_one, sliceTranslation_one]
  right_inv c := by
    show Tm _ (Tm _ c) = c
    rw [sliceTranslation_sliceTranslation (sh_Mk (rationalSlice_inv γ.2).1), ← Mk_mul, (rationalSlice_inv γ.2).2.2, Mk_one, sliceTranslation_one]
  measurable_toFun := measurable_sliceTranslation _
  measurable_invFun := measurable_sliceTranslation _

theorem TE_eq_Tm_Mk (γ : UnipotentSlicePoints k N r) (c : YCo k N r) : LeftMulCoordinateEquiv γ c = Tm (AdelicOfRationalMatrix γ.1) c := rfl

def MatrixOfRationalCoords (a : UnipotentCoordinateIndex N r → kA k) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) := yM N r (CoordinateFamilyEquiv k N r fun t => (a t : RamanujanSelberg.Ad k))

theorem Ma_apply_pos (a : UnipotentCoordinateIndex N r → kA k) (s : UnipotentCoordinateIndex N r) : MatrixOfRationalCoords a (pos s).1 (pos s).2 = (a s : RamanujanSelberg.Ad k) := by
  unfold MatrixOfRationalCoords; rw [yM_CE_apply_pos]

theorem injective_Ma : Function.Injective (MatrixOfRationalCoords : (UnipotentCoordinateIndex N r → kA k) → _) := fun a a' h => funext fun t =>
  Subtype.ext (by rw [← Ma_apply_pos, ← Ma_apply_pos, h])

theorem exists_Mk (a : UnipotentCoordinateIndex N r → kA k) : ∃ γ : UnipotentSlicePoints k N r, AdelicOfRationalMatrix γ.1 = MatrixOfRationalCoords a := by
  have hr : ∀ i j, ∃ y : k, algebraMap k (RamanujanSelberg.Ad k) y = MatrixOfRationalCoords a i j := fun i j => by
    by_cases e : i = j
    · subst e
      exact ⟨1, by rw [map_one]; exact ((hasUnipotentSliceShape_sliceMatrix _).1 i).symm⟩
    by_cases hp : IsCoordinatePosition N r i j
    · obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 (a (idx i j hp)).2
      exact ⟨y, by unfold MatrixOfRationalCoords; rw [yM_CE_apply_of_isP _ _ _ hp]; exact hy⟩
    · exact ⟨0, by unfold MatrixOfRationalCoords; rw [map_zero, yM_eq_zero_of_not_isP _ _ _ e hp]⟩
  choose f hf using hr
  have hM : AdelicOfRationalMatrix (Matrix.of f) = MatrixOfRationalCoords a := by
    ext i j
    simp [AdelicOfRationalMatrix, hf]
  exact ⟨⟨Matrix.of f, rationalSlice_of_hasUnipotentSliceShape (hM ▸ hasUnipotentSliceShape_sliceMatrix _)⟩, hM⟩

def cγ (γ : UnipotentSlicePoints k N r) : UnipotentCoordinateIndex N r → kA k :=
  fun t => ⟨AdelicOfRationalMatrix γ.1 (pos t).1 (pos t).2, AddMonoidHom.mem_range.2 ⟨γ.1 (pos t).1 (pos t).2, rfl⟩⟩

theorem Ma_eq_Mk (γ : UnipotentSlicePoints k N r) : MatrixOfRationalCoords (cγ γ) = AdelicOfRationalMatrix γ.1 :=
  sh_ext (hasUnipotentSliceShape_sliceMatrix _) (sh_Mk γ.2) fun i j hp => by
    simp only [MatrixOfRationalCoords]
    rw [yM_CE_apply_of_isP _ _ _ hp]
    simp only [cγ]
    simp only [pos_idx]

def Φ : (UnipotentCoordinateIndex N r → kA k) ≃ UnipotentSlicePoints k N r :=
  Equiv.ofBijective (fun a => (exists_Mk a).choose)
    ⟨fun a a' h => injective_Ma (by
      have h' : (exists_Mk a).choose = (exists_Mk a').choose := h
      rw [← (exists_Mk a).choose_spec, ← (exists_Mk a').choose_spec, h']),
      fun γ => ⟨cγ γ, Subtype.ext (Mk_inj (by rw [(exists_Mk (cγ γ)).choose_spec, Ma_eq_Mk]))⟩⟩

theorem Φ_spec (a : UnipotentCoordinateIndex N r → kA k) : AdelicOfRationalMatrix (Φ a).1 = MatrixOfRationalCoords a := (exists_Mk a).choose_spec

end ArtinGaloisProofs.UnipotentTiling
