import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.Unfolding
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

def IsUpperUnitriangularMatrix₃ {A : Type} [CommRing A] {r : ℕ} (g : Matrix (Fin r) (Fin r) A) : Prop :=
  (∀ i j : Fin r, j < i → g i j = 0) ∧ ∀ i, g i i = 1

theorem IsUpperUnitriangularMatrix₃.mul {A : Type} [CommRing A] {r : ℕ} {g h : Matrix (Fin r) (Fin r) A} (hg : IsUpperUnitriangularMatrix₃ g) (hh : IsUpperUnitriangularMatrix₃ h) :
    IsUpperUnitriangularMatrix₃ (g * h) := by
  constructor
  · intro i j hji
    rw [mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge l i with hl | hl
    · rw [hg.1 i l hl, zero_mul]
    · rw [hh.1 l j (lt_of_lt_of_le hji hl), mul_zero]
  · intro i
    rw [mul_apply, Finset.sum_eq_single i]
    · rw [hg.2, hh.2, one_mul]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h' | h'
      · rw [hg.1 i l h', zero_mul]
      · rw [hh.1 l i h', mul_zero]
    · intro h'; exact absurd (Finset.mem_univ i) h'

theorem IsUpperUnitriangularMatrix₃.inv {A : Type} [CommRing A] {r : ℕ} (g : GL (Fin r) A) (hg : IsUpperUnitriangularMatrix₃ g.val) : IsUpperUnitriangularMatrix₃ (g⁻¹).val := by
  have hbt : (g.val).BlockTriangular id := fun i j h => hg.1 i j h
  let _ : Invertible g.val := Units.invertible g
  have hinv : (g⁻¹ : GL (Fin r) A).val = (g.val)⁻¹ := by
    rw [Matrix.coe_units_inv]
  have hbt' : ((g.val)⁻¹).BlockTriangular id := blockTriangular_inv_of_blockTriangular hbt
  refine ⟨fun i j h => by rw [hinv]; exact hbt' h, fun i => ?_⟩
  have h1 : (g.val * (g⁻¹ : GL (Fin r) A).val) i i = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq]
  rw [mul_apply, Finset.sum_eq_single i] at h1
  · rwa [hg.2, one_mul] at h1
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h' | h'
    · rw [hg.1 i l h', zero_mul]
    · rw [hinv, hbt' h', mul_zero]
  · intro h'; exact absurd (Finset.mem_univ i) h'

theorem isUpperUnitriangular_of_mem_adelicUnipotent {k : Type} [Field k] [NumberField k] {r : ℕ} (u : AdelicUpperUnipotent k r) : IsUpperUnitriangularMatrix₃ u.1.val := by
  obtain ⟨u, hu⟩ := u
  show IsUpperUnitriangularMatrix₃ u.val
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact ⟨fun i j h => hx.1 h, hx.2⟩
  | one => exact ⟨fun i j h => by simp [one_apply, ne_of_gt h], fun i => by simp⟩
  | mul x y _ _ hx hy => rw [Units.val_mul]; exact hx.mul hy
  | inv x _ hx => exact IsUpperUnitriangularMatrix₃.inv x hx

variable {k : Fld} [NumberField k] {r : ℕ}

def gRow (π : RamanujanSelberg.Ad k → k) (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (i : Fin r) (j : ℕ) : k :=
  if h : i.val < j ∧ j < r then
    -π (u i ⟨j, h.2⟩ + ∑ l : Fin r, if hl : i.val < l.val ∧ l.val < j then
      algebraMap k (RamanujanSelberg.Ad k) (gRow π u i l.val) * u l ⟨j, h.2⟩ else 0)
  else if j = i.val then 1 else 0
termination_by j
decreasing_by exact hl.2

theorem gRow_lt (π : RamanujanSelberg.Ad k → k) (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (i : Fin r) (j : ℕ) (h : j < i.val) :
    gRow π u i j = 0 := by
  rw [gRow, dif_neg (by omega), if_neg (by omega)]

theorem gRow_self (π : RamanujanSelberg.Ad k → k) (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (i : Fin r) :
    gRow π u i i.val = 1 := by
  rw [gRow, dif_neg (by omega), if_pos rfl]

theorem gRow_gt (π : RamanujanSelberg.Ad k → k) (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (i j : Fin r) (h : i < j) :
    gRow π u i j.val = -π (u i j + ∑ l : Fin r, if i.val < l.val ∧ l.val < j.val then
      algebraMap k (RamanujanSelberg.Ad k) (gRow π u i l.val) * u l j else 0) := by
  rw [gRow, dif_pos ⟨h, j.2⟩]
  congr 2

def gMat (π : RamanujanSelberg.Ad k → k) (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) : Matrix (Fin r) (Fin r) k :=
  Matrix.of fun i j => gRow π u i j.val

theorem isUpperUnitriangular_gMat (π : RamanujanSelberg.Ad k → k) (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) : IsUpperUnitriangularMatrix₃ (gMat π u) :=
  ⟨fun i j h => gRow_lt π u i j.val h, fun i => gRow_self π u i⟩

theorem isUpperUnitriangular_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {g : Matrix (Fin r) (Fin r) A} (hg : IsUpperUnitriangularMatrix₃ g) :
    IsUpperUnitriangularMatrix₃ (g.map f) :=
  ⟨fun i j h => by rw [map_apply, hg.1 i j h, map_zero], fun i => by rw [map_apply, hg.2, map_one]⟩

theorem gMat_mul_gt (π : RamanujanSelberg.Ad k → k) (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (hu : IsUpperUnitriangularMatrix₃ u) (i j : Fin r) (h : i < j) :
    ((gMat π u).map (algebraMap k (RamanujanSelberg.Ad k)) * u) i j =
      (u i j + ∑ l : Fin r, if i.val < l.val ∧ l.val < j.val then
        algebraMap k (RamanujanSelberg.Ad k) (gRow π u i l.val) * u l j else 0) -
      algebraMap k (RamanujanSelberg.Ad k) (π (u i j + ∑ l : Fin r, if i.val < l.val ∧ l.val < j.val then
        algebraMap k (RamanujanSelberg.Ad k) (gRow π u i l.val) * u l j else 0)) := by
  rw [mul_apply]
  have key : ∀ l : Fin r, (gMat π u).map (algebraMap k (RamanujanSelberg.Ad k)) i l * u l j =
      (if l = i then u i j else 0) + (if i.val < l.val ∧ l.val < j.val then
        algebraMap k (RamanujanSelberg.Ad k) (gRow π u i l.val) * u l j else 0) +
      (if l = j then algebraMap k (RamanujanSelberg.Ad k) (gRow π u i j.val) else 0) := by
    intro l
    simp only [map_apply, gMat, of_apply]
    rcases lt_trichotomy l i with hl | hl | hl
    · rw [gRow_lt π u i l.val hl, map_zero, zero_mul, if_neg (ne_of_lt hl), if_neg (by omega),
        if_neg (ne_of_lt (lt_trans hl h))]; simp
    · subst hl
      rw [gRow_self, map_one, one_mul, if_pos rfl, if_neg (by omega), if_neg (ne_of_lt h)]; simp
    · rcases lt_trichotomy l j with hl' | hl' | hl'
      · rw [if_neg (ne_of_gt hl), if_pos ⟨hl, hl'⟩, if_neg (ne_of_lt hl')]; simp
      · subst hl'
        rw [hu.2, mul_one, if_neg (ne_of_gt hl), if_neg (by omega), if_pos rfl]; simp
      · rw [hu.1 l j hl', mul_zero, if_neg (ne_of_gt hl), if_neg (by omega), if_neg (ne_of_gt hl')]; simp
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _), gRow_gt π u i j h, map_neg]
  ring

omit [NumberField k] in
theorem det_eq_one_of_isUpperUnitriangular {F : Type} [Field F] {M : Matrix (Fin r) (Fin r) F} (hM : IsUpperUnitriangularMatrix₃ M) : M.det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i j h => hM.1 i j h)]
  exact Finset.prod_eq_one fun i _ => hM.2 i

omit [NumberField k] in
theorem inv_apply_eq_det_of_isUpperUnitriangular {F : Type} [Field F] {M : Matrix (Fin r) (Fin r) F} (hM : IsUpperUnitriangularMatrix₃ M) (i j : Fin r) :
    M⁻¹ i j = (M.updateRow j (Pi.single i 1)).det := by
  rw [Matrix.inv_def, det_eq_one_of_isUpperUnitriangular hM, Ring.inverse_one, one_smul, adjugate_apply]

omit [NumberField k] in
theorem updateRow_entry {F : Type} [Field F] (M : Matrix (Fin r) (Fin r) F) (i j a b : Fin r) :
    M.updateRow j (Pi.single i 1) a b = M a b ∨ M.updateRow j (Pi.single i 1) a b = 0 ∨
      M.updateRow j (Pi.single i 1) a b = 1 := by
  by_cases ha : a = j
  · subst ha
    rw [updateRow_self]
    by_cases hb : b = i
    · subst hb; right; right; simp
    · right; left; simp [Pi.single_apply, hb]
  · left; rw [updateRow_ne ha]

omit [NumberField k] in
theorem sign_smul_eq {R : Type} [CommRing R] (σ : Equiv.Perm (Fin r)) (x : R) :
    Equiv.Perm.sign σ • x = x ∨ Equiv.Perm.sign σ • x = -x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · left; rw [h, one_smul]
  · right; rw [h, Units.neg_smul, one_smul]

omit [NumberField k] in
theorem norm_det_le (A : Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ (r.factorial : ℝ) * c ^ r := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin r), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ c ^ r := by
    intro σ
    have hp : ‖∏ i, A (σ i) i‖ ≤ c ^ r := by
      rw [norm_prod]
      calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin r, c :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
        _ = c ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rcases sign_smul_eq σ (∏ i, A (σ i) i) with e | e <;> rw [e]
    · exact hp
    · rw [norm_neg]; exact hp
  calc ∑ σ : Equiv.Perm (Fin r), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ ∑ _σ : Equiv.Perm (Fin r), c ^ r :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = (r.factorial : ℝ) * c ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem val_det_le_one (w : RamanujanSelberg.Pl k) (A : Matrix (Fin r) (Fin r) (w.adicCompletion k))
    (h : ∀ i j, Valued.v (A i j) ≤ 1) : Valued.v A.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ fun σ _ => ?_
  have hp : Valued.v (∏ i, A (σ i) i) ≤ 1 := by
    rw [map_prod]; exact Finset.prod_le_one' fun i _ => h _ _
  rcases sign_smul_eq σ (∏ i, A (σ i) i) with e | e <;> rw [e]
  · exact hp
  · rw [Valuation.map_neg]; exact hp
end ArtinGaloisProofs.SliceL2Bound
