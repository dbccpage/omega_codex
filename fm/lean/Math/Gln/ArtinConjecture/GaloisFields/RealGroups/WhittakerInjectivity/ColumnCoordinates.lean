import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.ColumnStep
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrthogonalIntegrals.Assembly
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5_l2c
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N : ℕ}

abbrev StrictUpperIndex₂ (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}
abbrev UpperColumnIndex (N j : ℕ) := {s : StrictUpperIndex₂ N // j ≤ s.1.2.val}

def ext (j : ℕ) (y : UpperColumnIndex N j → ℝ) : StrictUpperIndex₂ N → ℝ := fun s => if h : j ≤ s.1.2.val then y ⟨s, h⟩ else 0
def UpperColumnUnipotent (j : ℕ) (y : UpperColumnIndex N j → ℝ) : Matrix (Fin N) (Fin N) ℂ := ArtinGalois.EllipticWhittakerLocal.uB (ext j y)

def ImaginaryColumnMatrix (j : ℕ) (d : Fin j → ℝ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a b =>
  if h : a.val < j ∧ b.val = j then Complex.I * (d ⟨a.val, h.1⟩ : ℂ) else 0
def uc (j : ℕ) (d : Fin j → ℝ) : Matrix (Fin N) (Fin N) ℂ := 1 + ImaginaryColumnMatrix j d

def merge (j : ℕ) (d : Fin j → ℝ) (y : UpperColumnIndex N (j + 1) → ℝ) : UpperColumnIndex N j → ℝ := fun t =>
  if h : t.1.1.2.val = j then d ⟨t.1.1.1.val, by have h2 := t.1.2; rw [Fin.lt_def] at h2; omega⟩
  else y ⟨t.1, by have := t.2; omega⟩

theorem UH_apply_eq_ite (j : ℕ) (y : UpperColumnIndex N j → ℝ) (a c : Fin N) : UpperColumnUnipotent j y a c =
    if a = c then 1 else if h : a < c ∧ j ≤ c.val then Complex.I * (y ⟨⟨(a, c), h.1⟩, h.2⟩ : ℂ) else 0 := by
  unfold UpperColumnUnipotent ArtinGalois.EllipticWhittakerLocal.uB ext
  simp only [Matrix.of_apply]
  split_ifs <;> simp_all

theorem UH_succ_mul_Ec_eq_self (j : ℕ) (y : UpperColumnIndex N (j + 1) → ℝ) (d : Fin j → ℝ) : UpperColumnUnipotent (j + 1) y * ImaginaryColumnMatrix j d = ImaginaryColumnMatrix j d := by
  ext a c
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [UH_apply_eq_ite]; simp
  · intro k _ hk
    by_cases hE : k.val < j ∧ c.val = j
    · rw [UH_apply_eq_ite, if_neg (Ne.symm hk), dif_neg (by omega), zero_mul]
    · simp [ImaginaryColumnMatrix, hE]
  · simp

theorem UH_merge_eq_mul_uc (j : ℕ) (d : Fin j → ℝ) (y : UpperColumnIndex N (j + 1) → ℝ) :
    UpperColumnUnipotent j (merge j d y) = UpperColumnUnipotent (j + 1) y * uc j d := by
  rw [uc, Matrix.mul_add, Matrix.mul_one, UH_succ_mul_Ec_eq_self]
  ext a c
  rw [Matrix.add_apply, UH_apply_eq_ite, UH_apply_eq_ite]
  simp only [ImaginaryColumnMatrix, Matrix.of_apply, merge]
  by_cases hac : a = c
  · subst hac; simp
    intro hp hq; omega
  · rw [if_neg hac, if_neg hac]
    by_cases hlt : a < c
    · have hv := Fin.lt_def.1 hlt
      by_cases hc : c.val = j
      · simp [hlt, hc]
        intro h; omega
      · by_cases hj : j ≤ c.val
        · have hj1 : j + 1 ≤ c.val := by omega
          simp [hlt, hc, hj, hj1]
        · have hj1 : ¬ j + 1 ≤ c.val := by omega
          simp [hlt, hc, hj, hj1]
    · have : ¬ (a.val < j ∧ c.val = j) := fun h => hlt (Fin.lt_def.2 (by omega))
      simp [hlt, this]

theorem UH_merge_eq_add_Ec (j : ℕ) (d : Fin j → ℝ) (y : UpperColumnIndex N (j + 1) → ℝ) :
    UpperColumnUnipotent j (merge j d y) = UpperColumnUnipotent (j + 1) y + ImaginaryColumnMatrix j d := by
  rw [UH_merge_eq_mul_uc, uc, Matrix.mul_add, Matrix.mul_one, UH_succ_mul_Ec_eq_self]

def σ1 (j : ℕ) (hj : j < N) : Fin j ≃ {t : UpperColumnIndex N j // t.1.1.2.val = j} where
  toFun k := ⟨⟨⟨(⟨k.val, by omega⟩, ⟨j, hj⟩), Fin.lt_def.2 k.2⟩, le_refl _⟩, rfl⟩
  invFun t := ⟨t.1.1.1.1.val, by have h2 := t.1.1.2; rw [Fin.lt_def] at h2; have := t.2; omega⟩
  left_inv k := rfl
  right_inv t := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact Prod.ext rfl (Fin.ext t.2.symm)

def σ2 (j : ℕ) : UpperColumnIndex N (j + 1) ≃ {t : UpperColumnIndex N j // ¬ t.1.1.2.val = j} where
  toFun s := ⟨⟨s.1, by have := s.2; omega⟩, by have := s.2; show ¬ s.1.1.2.val = j; omega⟩
  invFun t := ⟨t.1.1, by have := t.1.2; have := t.2; omega⟩
  left_inv s := rfl
  right_inv t := rfl

theorem merge_mp (j : ℕ) (hj : j < N) :
    MeasurePreserving (fun p : (Fin j → ℝ) × (UpperColumnIndex N (j + 1) → ℝ) => merge j p.1 p.2) (volume.prod volume) volume := by
  have e1 := (volume_preserving_piEquivPiSubtypeProd (fun _ : UpperColumnIndex N j => ℝ) (fun t => t.1.1.2.val = j)).symm
  have m1 := volume_preserving_arrowCongr' (σ1 j hj) (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have m2 := volume_preserving_arrowCongr' (σ2 (N := N) j) (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have := e1.comp (m1.prod m2)
  convert this using 1
  · rfl

end ArtinGaloisProofs.a5_l2c
