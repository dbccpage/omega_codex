import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.UnfoldingTiling
import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.ConjugationMeasure
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentTiling
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs
open ArtinGaloisProofs.DiagonalConjugationMeasure

variable {k : Fld} [NumberField k] {N r : ℕ}

instance borelSpace_adeles : BorelSpace (RamanujanSelberg.Ad k) := ⟨rfl⟩
instance secondCountableTopology_adeles : SecondCountableTopology (RamanujanSelberg.Ad k) := inferInstanceAs (SecondCountableTopology (ArtinGalois.UGrp.A k))
instance locallyCompactSpace_adeles : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstanceAs (LocallyCompactSpace (ArtinGalois.UGrp.A k))
instance t2Space_adeles : T2Space (RamanujanSelberg.Ad k) := inferInstanceAs (T2Space (ArtinGalois.UGrp.A k))

def IsCoordinatePosition (N r : ℕ) (i j : Fin N) : Prop := i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val

abbrev UnipotentCoordinateIndex (N r : ℕ) : Type := QL.InertMiddleCoordinates N r ⊕ QL.OffBlockIndex N r

def pos : UnipotentCoordinateIndex N r → Fin N × Fin N := Sum.elim (fun p => p.1) (fun p => p.1)

theorem isCoordinatePosition_pos (t : UnipotentCoordinateIndex N r) : IsCoordinatePosition N r (pos t).1 (pos t).2 := by
  rcases t with ⟨⟨i, j⟩, h1, h2, h3⟩ | ⟨⟨i, j⟩, h1, h2, h3, h4⟩
  · simp only [pos, Sum.elim_inl] at h1 h2 h3 ⊢
    have : i.val < j.val := h1
    exact ⟨h1, by omega, by omega⟩
  · exact ⟨h1, h2, h3⟩

def idx (i j : Fin N) (h : IsCoordinatePosition N r i j) : UnipotentCoordinateIndex N r :=
  if h' : r ≤ i.val ∧ j.val < N - r then Sum.inl ⟨(i, j), h.1, h'.1, h'.2⟩
  else Sum.inr ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩

theorem pos_idx (i j : Fin N) (h : IsCoordinatePosition N r i j) : pos (idx i j h) = (i, j) := by
  unfold idx; split_ifs <;> rfl

theorem idx_pos (t : UnipotentCoordinateIndex N r) : idx (pos t).1 (pos t).2 (isCoordinatePosition_pos t) = t := by
  rcases t with ⟨⟨i, j⟩, h1, h2, h3⟩ | ⟨⟨i, j⟩, h1, h2, h3, h4⟩
  · exact dif_pos (show r ≤ i.val ∧ j.val < N - r from ⟨h2, h3⟩)
  · exact dif_neg h4

def CoordinateFamilyEquiv (k : Fld) [NumberField k] (N r : ℕ) : (UnipotentCoordinateIndex N r → RamanujanSelberg.Ad k) ≃ᵐ YCo k N r :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ => RamanujanSelberg.Ad k)

theorem yM_diag_eq_one (c : YCo k N r) (i : Fin N) : yM N r c i i = 1 := by simp [yM]

theorem yM_eq_zero_of_not_isP (c : YCo k N r) (i j : Fin N) (hij : i ≠ j) (h : ¬ IsCoordinatePosition N r i j) : yM N r c i j = 0 := by
  have h' : ¬ (i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val) := h
  simp only [yM, of_apply, if_neg hij, dif_neg h']

theorem yM_CE_apply_of_isP (b : UnipotentCoordinateIndex N r → RamanujanSelberg.Ad k) (i j : Fin N) (h : IsCoordinatePosition N r i j) : yM N r (CoordinateFamilyEquiv k N r b) i j = b (idx i j h) := by
  have h' : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val := h
  simp only [yM, of_apply, if_neg h.1.ne, dif_pos h']
  unfold idx
  split_ifs <;> rfl

theorem yM_CE_apply_pos (b : UnipotentCoordinateIndex N r → RamanujanSelberg.Ad k) (t : UnipotentCoordinateIndex N r) : yM N r (CoordinateFamilyEquiv k N r b) (pos t).1 (pos t).2 = b t := by
  rw [yM_CE_apply_of_isP b _ _ (isCoordinatePosition_pos t), idx_pos]

def HasUnipotentSliceShape (N r : ℕ) {R : Type*} [Zero R] [One R] (M : Matrix (Fin N) (Fin N) R) : Prop :=
  (∀ i, M i i = 1) ∧ ∀ i j, i ≠ j → ¬ IsCoordinatePosition N r i j → M i j = 0

theorem hasUnipotentSliceShape_sliceMatrix (c : YCo k N r) : HasUnipotentSliceShape N r (yM N r c) := ⟨yM_diag_eq_one c, yM_eq_zero_of_not_isP c⟩

theorem sh_mul {R : Type*} [CommRing R] {M M' : Matrix (Fin N) (Fin N) R} (hM : HasUnipotentSliceShape N r M) (hM' : HasUnipotentSliceShape N r M') :
    HasUnipotentSliceShape N r (M * M') := by
  have nz : ∀ {X : Matrix (Fin N) (Fin N) R}, HasUnipotentSliceShape N r X → ∀ i j, X i j ≠ 0 → i = j ∨ IsCoordinatePosition N r i j :=
    fun {X} hX i j h => by
      by_contra h'
      push Not at h'
      exact h (hX.2 i j h'.1 h'.2)
  refine ⟨fun i => ?_, fun i j hij hp => ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i, hM.1, hM'.1, one_mul]
    · intro l _ hl
      by_contra h
      rcases nz hM i l (left_ne_zero_of_mul h) with e | e
      · exact hl e.symm
      rcases nz hM' l i (right_ne_zero_of_mul h) with e' | e'
      · exact hl e'
      exact lt_asymm e.1 e'.1
    · simp
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_contra h
    rcases nz hM i l (left_ne_zero_of_mul h) with e | e
    · subst e
      rcases nz hM' i j (right_ne_zero_of_mul h) with e' | e'
      · exact hij e'
      · exact hp e'
    rcases nz hM' l j (right_ne_zero_of_mul h) with e' | e'
    · subst e'
      exact hp e
    exact hp ⟨e.1.trans e'.1, e'.2.1, e.2.2⟩

def co (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) : YCo k N r := (fun p => M p.1.1 p.1.2, fun p => M p.1.1 p.1.2)

theorem sh_ext {R : Type*} [Zero R] [One R] {M M' : Matrix (Fin N) (Fin N) R} (hM : HasUnipotentSliceShape N r M) (hM' : HasUnipotentSliceShape N r M')
    (h : ∀ i j, IsCoordinatePosition N r i j → M i j = M' i j) : M = M' := by
  ext i j
  by_cases e : i = j
  · subst e; rw [hM.1, hM'.1]
  by_cases hp : IsCoordinatePosition N r i j
  · exact h i j hp
  · rw [hM.2 i j e hp, hM'.2 i j e hp]

theorem sliceMatrix_coords_of_hasUnipotentSliceShape {M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (hM : HasUnipotentSliceShape N r M) : yM N r (co M) = M := by
  refine sh_ext (hasUnipotentSliceShape_sliceMatrix _) hM fun i j h => ?_
  have h' : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val := h
  simp only [yM, of_apply, if_neg h.1.ne, dif_pos h', co]
  split_ifs <;> rfl

theorem tilingCoords_sliceMatrix [IsCMField k] (c : YCo k N r) : co (yM N r c) = c := by
  apply yfull_inj
  apply Units.ext
  rw [yfull_val, yfull_val, sliceMatrix_coords_of_hasUnipotentSliceShape (hasUnipotentSliceShape_sliceMatrix c)]

theorem CE_entries_eq_co (X : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) : CoordinateFamilyEquiv k N r (fun s => X (pos s).1 (pos s).2) = co X := rfl

def Tm (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (c : YCo k N r) : YCo k N r := co (M * yM N r c)

theorem yM_Tm_eq_mul {M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (hM : HasUnipotentSliceShape N r M) (c : YCo k N r) :
    yM N r (Tm M c) = M * yM N r c := sliceMatrix_coords_of_hasUnipotentSliceShape (sh_mul hM (hasUnipotentSliceShape_sliceMatrix c))

theorem sliceTranslation_sliceTranslation {M M' : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (hM' : HasUnipotentSliceShape N r M') (c : YCo k N r) :
    Tm M (Tm M' c) = Tm (M * M') c := by
  simp only [Tm]
  rw [sliceMatrix_coords_of_hasUnipotentSliceShape (sh_mul hM' (hasUnipotentSliceShape_sliceMatrix c)), Matrix.mul_assoc]

theorem sliceTranslation_one [IsCMField k] (c : YCo k N r) : Tm (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) c = c := by
  simp only [Tm, Matrix.one_mul, tilingCoords_sliceMatrix]

theorem measurable_sliceMatrix_entry (i j : Fin N) : Measurable fun c : YCo k N r => yM N r c i j := by
  by_cases h1 : i = j
  · simp only [yM, of_apply, if_pos h1]; exact measurable_const
  by_cases h2 : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val
  · by_cases h3 : r ≤ i.val ∧ j.val < N - r
    · simp only [yM, of_apply, if_neg h1, dif_pos h2, dif_pos h3]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [yM, of_apply, if_neg h1, dif_pos h2, dif_neg h3]
      exact (measurable_pi_apply _).comp measurable_snd
  · simp only [yM, of_apply, if_neg h1, dif_neg h2]; exact measurable_const

theorem measurable_sliceTranslation (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) : Measurable (Tm M : YCo k N r → YCo k N r) := by
  have h : ∀ i j, Measurable fun c : YCo k N r => (M * yM N r c) i j := fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ => (continuous_const.mul continuous_id).measurable.comp (measurable_sliceMatrix_entry _ _)
  exact Measurable.prodMk (measurable_pi_iff.2 fun p => h _ _) (measurable_pi_iff.2 fun p => h _ _)

end ArtinGaloisProofs.UnipotentTiling
