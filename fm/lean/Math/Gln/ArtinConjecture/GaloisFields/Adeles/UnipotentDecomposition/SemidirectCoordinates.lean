import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.RationalTranslates
import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.ConjugationMeasure
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Unitriangular
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentMeasureDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs
open ArtinGaloisProofs.DiagonalConjugationMeasure

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

def toPositionCoords (c : YCo k N r) : UnipotentPosition N r → RamanujanSelberg.Ad k := fun p =>
  if h : r ≤ p.1.1.val ∧ p.1.2.val < N - r then c.1 ⟨p.1, p.2.1, h.1, h.2⟩
  else c.2 ⟨p.1, p.2.1, by have := p.2.2.1; omega, by have := p.2.2.2; omega, h⟩

def ofPositionCoords (c : UnipotentPosition N r → RamanujanSelberg.Ad k) : YCo k N r :=
  (fun p => c ⟨p.1, p.2.1, by have := p.2.2.2; omega, by have := p.2.2.1; omega⟩,
   fun p => c ⟨p.1, p.2.1, by have := p.2.2.1; omega, by have := p.2.2.2.1; omega⟩)

theorem toPositionCoords_ofPositionCoords (c : UnipotentPosition N r → RamanujanSelberg.Ad k) : toPositionCoords (ofPositionCoords c) = c := funext fun p => by
  simp only [toPositionCoords, ofPositionCoords]; split_ifs <;> rfl

theorem ofPositionCoords_toPositionCoords (c : YCo k N r) : ofPositionCoords (toPositionCoords c) = c := by
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · simp only [toPositionCoords, ofPositionCoords]; rw [dif_pos ⟨p.2.2.1, p.2.2.2⟩]
  · simp only [toPositionCoords, ofPositionCoords]; rw [dif_neg p.2.2.2.2]

theorem coordinateMatrix_eq_positionMatrix (c : YCo k N r) : yM N r c = yP N r (toPositionCoords c) := by
  ext i j
  simp only [yM, yP, of_apply, toPositionCoords, IsUnipotentPosition]
  by_cases e : i = j
  · simp [e]
  simp only [if_neg e]
  by_cases h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val
  · have h2 : i < j ∧ r ≤ j.val ∧ i.val < N - r := ⟨h.1, by omega, by omega⟩
    rw [dif_pos h, dif_pos h2]
  · have h2 : ¬ (i < j ∧ r ≤ j.val ∧ i.val < N - r) := fun h2 => h ⟨h2.1, by omega, by omega⟩
    rw [dif_neg h, dif_neg h2]

theorem det_yP (c : UnipotentPosition N r → RamanujanSelberg.Ad k) : (yP N r c).det = 1 := by
  have ht : (yP N r c).BlockTriangular id := fun i j (h : j < i) =>
    (YS_yP c).2 i j h.ne' (fun q => lt_asymm q.1 h)
  rw [Matrix.det_of_upperTriangular ht]
  exact Finset.prod_eq_one fun i _ => (YS_yP c).1 i

def yU (N r : ℕ) (c : UnipotentPosition N r → RamanujanSelberg.Ad k) : RamanujanSelberg.G k N := GlobalChoices.un (yP N r c)

theorem coe_yU_eq_yP (c : UnipotentPosition N r → RamanujanSelberg.Ad k) : ((yU N r c : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = yP N r c :=
  coe_unitOfMatrix_eq _ (yP N r c).adjugate (by rw [Matrix.mul_adjugate, det_yP, one_smul])
    (by rw [Matrix.adjugate_mul, det_yP, one_smul])

theorem coe_yU_inv_eq_adjugate (c : UnipotentPosition N r → RamanujanSelberg.Ad k) :
    (((yU N r c)⁻¹ : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = (yP N r c).adjugate := by
  rw [Matrix.coe_units_inv, coe_yU_eq_yP, Matrix.inv_def, det_yP, Ring.inverse_one, one_smul]

theorem yfull_eq (c : YCo k N r) : yfull N r c = yU N r (toPositionCoords c) :=
  Units.ext (by rw [yfull_val, coe_yU_eq_yP, coordinateMatrix_eq_positionMatrix])

theorem blockTriangular_of_mem_adelicUnipotent {u : RamanujanSelberg.G k r} (hu : u ∈ AdelicUpperUnipotent k r) : (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)).BlockTriangular id :=
  (blockTriangular_and_diag_eq_one_of_unipotent hu).1

theorem blockDiagonalMatrix_blockTriangular {x₁ x₃ : RamanujanSelberg.G k r} (h₁ : x₁ ∈ AdelicUpperUnipotent k r) (h₃ : x₃ ∈ AdelicUpperUnipotent k r) :
    (dgM N r x₁ x₃).BlockTriangular id := fun i j (h : j < i) => by
  by_contra hz
  exact lt_asymm h ((blockDiagonalMatrix_diag_and_support h₁ h₃ i).2 j (ne_of_gt h) hz).1

theorem psi_mem (hr : 2 * r < N) (x : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) (c : UnipotentPosition N r → RamanujanSelberg.Ad k) :
    yU N r c * dg N r (x.1 : RamanujanSelberg.G k r) x.2 ∈ AdelicUpperUnipotent k N := by
  rw [ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq]
  have hy : (yP N r c).BlockTriangular id := fun i j (h : j < i) =>
    (YS_yP c).2 i j h.ne' (fun q => lt_asymm q.1 h)
  refine ⟨?_, fun i => ?_⟩
  · rw [Units.val_mul, coe_yU_eq_yP, coe_blockDiagonal hr]; exact hy.mul (blockDiagonalMatrix_blockTriangular x.1.2 x.2.2)
  · rw [Units.val_mul, coe_yU_eq_yP, coe_blockDiagonal hr, ArtinGaloisProofs.a12_unimod.diag_mul hy (blockDiagonalMatrix_blockTriangular x.1.2 x.2.2), (YS_yP c).1,
      (blockDiagonalMatrix_diag_and_support x.1.2 x.2.2 i).1, one_mul]

def Psi (hr : 2 * r < N) (z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k)) : AdelicUpperUnipotent k N :=
  ⟨yU N r z.2 * dg N r (z.1.1 : RamanujanSelberg.G k r) z.1.2, psi_mem hr z.1 z.2⟩

theorem Psi_val (hr : 2 * r < N) (z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k)) :
    (((Psi hr z : AdelicUpperUnipotent k N) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = yP N r z.2 * dgM N r z.1.1 z.1.2 := by
  simp only [Psi, Units.val_mul, coe_yU_eq_yP, coe_blockDiagonal hr]

def e1 (hr : 2 * r < N) (i : Fin r) : Fin N := ⟨i.val, by omega⟩
def e3 (hr : 2 * r < N) (i : Fin r) : Fin N := ⟨i.val + (N - r), by omega⟩

theorem e1_inj (hr : 2 * r < N) : Function.Injective (e1 hr) := fun a b h => Fin.ext (by simpa [e1] using congrArg Fin.val h)
theorem e3_inj (hr : 2 * r < N) : Function.Injective (e3 hr) := fun a b h => Fin.ext (by simpa [e3] using congrArg Fin.val h)

theorem mem_e1 (hr : 2 * r < N) (l : Fin N) (h : l.val < r) : l ∈ Set.range (e1 hr) := ⟨⟨l.val, h⟩, Fin.ext rfl⟩
theorem mem_e3 (hr : 2 * r < N) (l : Fin N) (h : N - r ≤ l.val) : l ∈ Set.range (e3 hr) :=
  ⟨⟨l.val - (N - r), by omega⟩, Fin.ext (by simp [e3]; omega)⟩

theorem mul_thru {n m : ℕ} {R : Type*} [CommRing R] (e : Fin m → Fin n) (he : Function.Injective e)
    (P Q : Matrix (Fin n) (Fin n) R) (i j : Fin n) (h : ∀ l, l ∉ Set.range e → P i l * Q l j = 0) :
    (P * Q) i j = ∑ l', P i (e l') * Q (e l') j := by
  rw [Matrix.mul_apply]; exact (Fintype.sum_of_injective e he _ _ h (fun _ => rfl)).symm

theorem blockDiagonalMatrix_apply_firstBlock (hr : 2 * r < N) (x₁ x₃ : RamanujanSelberg.G k r) (i j : Fin r) : dgM N r x₁ x₃ (e1 hr i) (e1 hr j) = x₁.val i j := by
  simp only [dgM, of_apply, e1]; rw [dif_pos ⟨i.2, j.2⟩]

theorem blockDiagonalMatrix_apply_thirdBlock (hr : 2 * r < N) (x₁ x₃ : RamanujanSelberg.G k r) (i j : Fin r) : dgM N r x₁ x₃ (e3 hr i) (e3 hr j) = x₃.val i j := by
  simp only [dgM, of_apply, e3]
  rw [dif_neg (by omega), dif_pos ⟨by omega, by omega⟩]
  have key : ∀ (a : Fin r) (h : a.val + (N - r) - (N - r) < r), (⟨a.val + (N - r) - (N - r), h⟩ : Fin r) = a :=
    fun a h => Fin.ext (by simp)
  rw [key i, key j]

theorem blockDiagonalMatrix_apply_below_firstBlock (x₁ x₃ : RamanujanSelberg.G k r) (l j : Fin N) (hj : j.val < r) (hl : r ≤ l.val) (hr : 2 * r < N) :
    dgM N r x₁ x₃ l j = 0 := by
  simp only [dgM, of_apply]
  rw [dif_neg (by omega), dif_neg (by omega), if_neg (fun e => by rw [e] at hl; omega)]

theorem apply_eq_zero_of_mem_UA_of_lt {u : RamanujanSelberg.G k N} (hu : u ∈ AdelicUpperUnipotent k N) {i l : Fin N} (h : l < i) : u.val i l = 0 := (blockTriangular_and_diag_eq_one_of_unipotent hu).1 h

theorem sum_firstBlock_mul_eq (hr : 2 * r < N) {u v : RamanujanSelberg.G k N} (hv : v ∈ AdelicUpperUnipotent k N) (i j : Fin r) :
    ∑ l, u.val (e1 hr i) (e1 hr l) * v.val (e1 hr l) (e1 hr j) = (u.val * v.val) (e1 hr i) (e1 hr j) := by
  rw [mul_thru (e1 hr) (e1_inj hr)]
  intro l hl
  have : r ≤ l.val := by by_contra h; exact hl (mem_e1 hr l (by omega))
  rw [apply_eq_zero_of_mem_UA_of_lt hv (show e1 hr j < l from by simp only [e1, Fin.lt_def]; omega), mul_zero]

theorem sum_thirdBlock_mul_eq (hr : 2 * r < N) {u v : RamanujanSelberg.G k N} (hu : u ∈ AdelicUpperUnipotent k N) (i j : Fin r) :
    ∑ l, u.val (e3 hr i) (e3 hr l) * v.val (e3 hr l) (e3 hr j) = (u.val * v.val) (e3 hr i) (e3 hr j) := by
  rw [mul_thru (e3 hr) (e3_inj hr)]
  intro l hl
  have : l.val < N - r := by by_contra h; exact hl (mem_e3 hr l (by omega))
  rw [apply_eq_zero_of_mem_UA_of_lt hu (show l < e3 hr i from by simp only [e3, Fin.lt_def]; omega), zero_mul]

def diagonalBlockElement (e : Fin r → Fin N) (u : RamanujanSelberg.G k N)
    (h1 : ∀ i j, ∑ l, u.val (e i) (e l) * (u⁻¹).val (e l) (e j) = (u.val * (u⁻¹).val) (e i) (e j))
    (h2 : ∀ i j, ∑ l, (u⁻¹).val (e i) (e l) * u.val (e l) (e j) = ((u⁻¹).val * u.val) (e i) (e j))
    (he : Function.Injective e) : RamanujanSelberg.G k r :=
  ⟨of fun i j => u.val (e i) (e j), of fun i j => (u⁻¹).val (e i) (e j),
    by ext i j; rw [Matrix.mul_apply]; simp only [of_apply]; rw [h1, Units.mul_inv, Matrix.one_apply, Matrix.one_apply]
       simp [he.eq_iff],
    by ext i j; rw [Matrix.mul_apply]; simp only [of_apply]; rw [h2, Units.inv_mul, Matrix.one_apply, Matrix.one_apply]
       simp [he.eq_iff]⟩

theorem blk_mem (e : Fin r → Fin N) (he : StrictMono e) (u : RamanujanSelberg.G k N) (hu : u ∈ AdelicUpperUnipotent k N) h1 h2 :
    diagonalBlockElement e u h1 h2 he.injective ∈ AdelicUpperUnipotent k r := by
  rw [ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq]
  refine ⟨fun i j (h : j < i) => apply_eq_zero_of_mem_UA_of_lt hu (he h), fun i => (blockTriangular_and_diag_eq_one_of_unipotent hu).2 (e i)⟩

theorem e1_mono (hr : 2 * r < N) : StrictMono (e1 hr) := fun a b h => by
  change a.val < b.val; exact h
theorem e3_mono (hr : 2 * r < N) : StrictMono (e3 hr) := fun a b h => by
  change a.val + (N - r) < b.val + (N - r); have : a.val < b.val := h; omega

def b1 (hr : 2 * r < N) (u : AdelicUpperUnipotent k N) : AdelicUpperUnipotent k r :=
  ⟨diagonalBlockElement (e1 hr) u.1 (fun i j => sum_firstBlock_mul_eq hr (inv_mem u.2) i j) (fun i j => sum_firstBlock_mul_eq hr u.2 i j) (e1_inj hr),
    blk_mem _ (e1_mono hr) _ u.2 _ _⟩

def b3 (hr : 2 * r < N) (u : AdelicUpperUnipotent k N) : AdelicUpperUnipotent k r :=
  ⟨diagonalBlockElement (e3 hr) u.1 (fun i j => sum_thirdBlock_mul_eq hr u.2 i j) (fun i j => sum_thirdBlock_mul_eq hr (inv_mem u.2) i j) (e3_inj hr),
    blk_mem _ (e3_mono hr) _ u.2 _ _⟩

def SemidirectCoordinates₂ (hr : 2 * r < N) (u : AdelicUpperUnipotent k N) : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k) :=
  ((b1 hr u, b3 hr u), fun p => ((u : RamanujanSelberg.G k N).val *
    dgM N r ((b1 hr u : RamanujanSelberg.G k r)⁻¹) ((b3 hr u : RamanujanSelberg.G k r)⁻¹)) p.1.1 p.1.2)

theorem b1_inv_val (hr : 2 * r < N) (u : AdelicUpperUnipotent k N) (i j : Fin r) :
    ((b1 hr u : RamanujanSelberg.G k r)⁻¹).val i j = ((u : RamanujanSelberg.G k N)⁻¹).val (e1 hr i) (e1 hr j) := rfl
theorem b3_inv_val (hr : 2 * r < N) (u : AdelicUpperUnipotent k N) (i j : Fin r) :
    ((b3 hr u : RamanujanSelberg.G k r)⁻¹).val i j = ((u : RamanujanSelberg.G k N)⁻¹).val (e3 hr i) (e3 hr j) := rfl

theorem hasUnipotentShape_mul_blockDiagonal_inv (hr : 2 * r < N) (u : AdelicUpperUnipotent k N) :
    HasUnipotentShape N r ((u : RamanujanSelberg.G k N).val * dgM N r ((b1 hr u : RamanujanSelberg.G k r)⁻¹) ((b3 hr u : RamanujanSelberg.G k r)⁻¹)) := by
  have hU := blockTriangular_and_diag_eq_one_of_unipotent u.2
  have m1 := inv_mem (b1 hr u).2
  have m3 := inv_mem (b3 hr u).2
  have hbt := blockDiagonalMatrix_blockTriangular (N := N) m1 m3
  constructor
  · intro i
    rw [ArtinGaloisProofs.a12_unimod.diag_mul hU.1 hbt, hU.2, (blockDiagonalMatrix_diag_and_support (N := N) m1 m3 i).1, one_mul]
  · intro i j hij hq
    rcases lt_or_gt_of_ne hij with h | h
    swap
    · exact (hU.1.mul hbt) h
    have hlt : i.val < j.val := h
    have hq' : j.val < r ∨ N - r ≤ i.val := by
      by_contra hc
      exact hq ⟨h, by omega, by omega⟩
    rcases hq' with hj | hi
    · obtain ⟨j', rfl⟩ := mem_e1 hr j hj
      obtain ⟨i', rfl⟩ := mem_e1 hr i (by omega)
      rw [mul_thru (e1 hr) (e1_inj hr)]
      · simp only [blockDiagonalMatrix_apply_firstBlock, b1_inv_val]
        rw [sum_firstBlock_mul_eq hr (inv_mem u.2), Units.mul_inv, Matrix.one_apply_ne hij]
      · intro l hl
        have : r ≤ l.val := by by_contra hc; exact hl (mem_e1 hr l (by omega))
        rw [blockDiagonalMatrix_apply_below_firstBlock _ _ l _ j'.2 this hr, mul_zero]
    · obtain ⟨i', rfl⟩ := mem_e3 hr i hi
      obtain ⟨j', rfl⟩ := mem_e3 hr j (by omega)
      rw [mul_thru (e3 hr) (e3_inj hr)]
      · simp only [blockDiagonalMatrix_apply_thirdBlock, b3_inv_val]
        rw [sum_thirdBlock_mul_eq hr u.2, Units.mul_inv, Matrix.one_apply_ne hij]
      · intro l hl
        have : l.val < N - r := by by_contra hc; exact hl (mem_e3 hr l (by omega))
        rw [apply_eq_zero_of_mem_UA_of_lt u.2 (show l < e3 hr i' from by change l.val < i'.val + (N - r); omega), zero_mul]

theorem mul_blockDiagonalMatrix_mul_inv_cancel (hr : 2 * r < N) (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (x₁ x₃ : RamanujanSelberg.G k r) :
    M * dgM N r x₁ x₃ * dgM N r x₁⁻¹ x₃⁻¹ = M := by
  rw [Matrix.mul_assoc, blockDiagonalMatrix_mul₂ hr, mul_inv_cancel, mul_inv_cancel, blockDiagonalMatrix_one₂, Matrix.mul_one]

theorem cancel_dg' (hr : 2 * r < N) (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (x₁ x₃ : RamanujanSelberg.G k r) :
    M * dgM N r x₁⁻¹ x₃⁻¹ * dgM N r x₁ x₃ = M := by
  rw [Matrix.mul_assoc, blockDiagonalMatrix_mul₂ hr, inv_mul_cancel, inv_mul_cancel, blockDiagonalMatrix_one₂, Matrix.mul_one]

theorem Psi_Pinv_eq_self (hr : 2 * r < N) (u : AdelicUpperUnipotent k N) : Psi hr (SemidirectCoordinates₂ hr u) = u := by
  apply Subtype.ext; apply Units.ext
  rw [Psi_val]
  simp only [SemidirectCoordinates₂]
  rw [← eq_yP_of_YS (hasUnipotentShape_mul_blockDiagonal_inv hr u), cancel_dg' hr]

theorem Psi_e1 (hr : 2 * r < N) (z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k)) (i j : Fin r) :
    (((Psi hr z : AdelicUpperUnipotent k N) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (e1 hr i) (e1 hr j) = (z.1.1 : RamanujanSelberg.G k r).val i j := by
  rw [Psi_val, Matrix.mul_apply, Finset.sum_eq_single (e1 hr i)]
  · rw [(YS_yP z.2).1, one_mul, blockDiagonalMatrix_apply_firstBlock]
  · intro l _ hl
    by_cases hz : yP N r z.2 (e1 hr i) l = 0
    · rw [hz, zero_mul]
    rcases eq_or_Yq_of_YS_of_ne_zero (YS_yP z.2) hz with e | q
    · exact absurd e.symm hl
    rw [blockDiagonalMatrix_apply_below_firstBlock _ _ l (e1 hr j) j.2 (by have := q.1; have := q.2.1; change i.val < l.val at *; omega) hr, mul_zero]
  · simp

theorem Psi_e3 (hr : 2 * r < N) (z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k)) (i j : Fin r) :
    (((Psi hr z : AdelicUpperUnipotent k N) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (e3 hr i) (e3 hr j) = (z.1.2 : RamanujanSelberg.G k r).val i j := by
  rw [Psi_val, Matrix.mul_apply, Finset.sum_eq_single (e3 hr i)]
  · rw [(YS_yP z.2).1, one_mul, blockDiagonalMatrix_apply_thirdBlock]
  · intro l _ hl
    by_cases hz : yP N r z.2 (e3 hr i) l = 0
    · rw [hz, zero_mul]
    rcases eq_or_Yq_of_YS_of_ne_zero (YS_yP z.2) hz with e | q
    · exact absurd e.symm hl
    exact absurd q.2.2 (by change ¬ (i.val + (N - r) < N - r); omega)
  · simp

theorem Psi_inj (hr : 2 * r < N) : Function.Injective (Psi (k := k) hr) := by
  rintro ⟨⟨x₁, x₃⟩, c⟩ ⟨⟨x₁', x₃'⟩, c'⟩ h
  have h1 : x₁ = x₁' := Subtype.ext (Units.ext (Matrix.ext fun i j => by
    have a := Psi_e1 hr ((x₁, x₃), c) i j
    have b := Psi_e1 hr ((x₁', x₃'), c') i j
    rw [h] at a; exact a.symm.trans b))
  have h3 : x₃ = x₃' := Subtype.ext (Units.ext (Matrix.ext fun i j => by
    have a := Psi_e3 hr ((x₁, x₃), c) i j
    have b := Psi_e3 hr ((x₁', x₃'), c') i j
    rw [h] at a; exact a.symm.trans b))
  subst h1; subst h3
  have hv := congrArg (fun u : AdelicUpperUnipotent k N => ((u : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))) h
  simp only [Psi_val] at hv
  have hc : yP N r c = yP N r c' := by
    rw [← mul_blockDiagonalMatrix_mul_inv_cancel hr (yP N r c) x₁ x₃, ← mul_blockDiagonalMatrix_mul_inv_cancel hr (yP N r c') x₁ x₃, hv]
  rw [eq_of_yP_eq hc]

theorem Pinv_Psi_eq_self (hr : 2 * r < N) (z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k)) : SemidirectCoordinates₂ hr (Psi hr z) = z :=
  Psi_inj hr (Psi_Pinv_eq_self hr _)

def Adj (a : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) (c : UnipotentPosition N r → RamanujanSelberg.Ad k) : UnipotentPosition N r → RamanujanSelberg.Ad k := fun p =>
  (dgM N r (a.1 : RamanujanSelberg.G k r) a.2 * yP N r c * dgM N r ((a.1 : RamanujanSelberg.G k r)⁻¹) ((a.2 : RamanujanSelberg.G k r)⁻¹)) p.1.1 p.1.2

theorem adj_conj (hr : 2 * r < N) (a : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) (c : UnipotentPosition N r → RamanujanSelberg.Ad k) :
    dgM N r (a.1 : RamanujanSelberg.G k r) a.2 * yP N r c * dgM N r ((a.1 : RamanujanSelberg.G k r)⁻¹) ((a.2 : RamanujanSelberg.G k r)⁻¹) =
      yM N r ((ofPositionCoords c).1, LF N r (dgM N r ((a.1 : RamanujanSelberg.G k r)⁻¹) ((a.2 : RamanujanSelberg.G k r)⁻¹))
        (dgM N r (a.1 : RamanujanSelberg.G k r) a.2) (ofPositionCoords c).2) := by
  have e : yP N r c = yM N r (ofPositionCoords c) := by rw [coordinateMatrix_eq_positionMatrix, toPositionCoords_ofPositionCoords]
  rw [e]
  exact conj_coordinateMatrix_eq hr (fun i => blockDiagonalMatrix_diag_and_support (inv_mem a.1.2) (inv_mem a.2.2) i) (fun i => blockDiagonalMatrix_diag_and_support a.1.2 a.2.2 i)
    (by rw [blockDiagonalMatrix_mul₂ hr, mul_inv_cancel, mul_inv_cancel, blockDiagonalMatrix_one₂]) _

theorem positionMatrix_adjoint_eq_conj (hr : 2 * r < N) (a : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) (c : UnipotentPosition N r → RamanujanSelberg.Ad k) :
    yP N r (Adj a c) = dgM N r (a.1 : RamanujanSelberg.G k r) a.2 * yP N r c * dgM N r ((a.1 : RamanujanSelberg.G k r)⁻¹) ((a.2 : RamanujanSelberg.G k r)⁻¹) :=
  (eq_yP_of_YS (by rw [adj_conj hr, coordinateMatrix_eq_positionMatrix]; exact YS_yP _)).symm

theorem adj_eq (hr : 2 * r < N) (a : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) (c : UnipotentPosition N r → RamanujanSelberg.Ad k) :
    Adj a c = toPositionCoords ((ofPositionCoords c).1, LF N r (dgM N r ((a.1 : RamanujanSelberg.G k r)⁻¹) ((a.2 : RamanujanSelberg.G k r)⁻¹))
        (dgM N r (a.1 : RamanujanSelberg.G k r) a.2) (ofPositionCoords c).2) :=
  eq_of_yP_eq (by rw [positionMatrix_adjoint_eq_conj hr, adj_conj hr, coordinateMatrix_eq_positionMatrix])

theorem Psi_mul (hr : 2 * r < N) (a x : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) (w c : UnipotentPosition N r → RamanujanSelberg.Ad k) :
    Psi hr (a, w) * Psi hr (x, c) = Psi hr (a * x, mulC w (Adj a c)) := by
  apply Subtype.ext; apply Units.ext
  rw [Subgroup.coe_mul, Units.val_mul, Psi_val, Psi_val, Psi_val, yP_mulC_eq_mul, positionMatrix_adjoint_eq_conj hr]
  simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
  rw [← blockDiagonalMatrix_mul₂ hr]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (dgM N r ((a.1 : RamanujanSelberg.G k r)⁻¹) ((a.2 : RamanujanSelberg.G k r)⁻¹)), blockDiagonalMatrix_mul₂ hr, inv_mul_cancel,
    inv_mul_cancel, blockDiagonalMatrix_one₂, Matrix.one_mul]

end ArtinGaloisProofs.UnipotentMeasureDecomposition
