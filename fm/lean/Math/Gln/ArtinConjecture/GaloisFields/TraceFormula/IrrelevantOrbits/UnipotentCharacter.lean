import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.SumByOrbits
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbits
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OBad

section ring
variable {R : Type} [CommRing R] {N : ℕ}
def IsUnitriangularMatrix (u : Matrix (Fin N) (Fin N) R) : Prop := u.BlockTriangular id ∧ ∀ i, u i i = 1

theorem isUnitriangularMatrix_mul {a b : Matrix (Fin N) (Fin N) R} (ha : IsUnitriangularMatrix a) (hb : IsUnitriangularMatrix b) : IsUnitriangularMatrix (a * b) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    rcases lt_or_ge l i with h | h
    · simp [ha.1 h]
    · simp [hb.1 (show id j < id l from lt_of_lt_of_le hij h)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [ha.2 i, hb.2 i]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · simp [ha.1 (show id l < id i from h)]
      · simp [hb.1 (show id i < id l from h)]
    · simp

theorem isUnitriangularMatrix_of_left_inverse {u v : Matrix (Fin N) (Fin N) R} (hu : IsUnitriangularMatrix u) (hvu : v * u = 1) : IsUnitriangularMatrix v := by
  have hv : v = u⁻¹ := (Matrix.inv_eq_left_inv hvu).symm
  have hbv : v.BlockTriangular id := by
    let _ : Invertible u := invertibleOfLeftInverse u v hvu
    rw [hv]; exact Matrix.blockTriangular_inv_of_blockTriangular hu.1
  refine ⟨hbv, fun i => ?_⟩
  have := congrFun (congrFun hvu i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at this
  · simpa [hu.2 i] using this
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with h | h
    · simp [hbv (show id b < id i from h)]
    · simp [hu.1 (show id i < id b from h)]
  · simp

def sd (u : Matrix (Fin N) (Fin N) R) : R := ∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then u i j else 0

theorem sd_mul {a b : Matrix (Fin N) (Fin N) R} (ha : IsUnitriangularMatrix a) (hb : IsUnitriangularMatrix b) : sd (a * b) = sd a + sd b := by
  unfold sd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · have hne : i ≠ j := fun h => by rw [h] at hij; omega
    rw [Matrix.mul_apply, Fintype.sum_eq_add i j hne]
    · rw [ha.2 i, hb.2 j, one_mul, mul_one, add_comm]
    · intro l ⟨hli, hlj⟩
      rcases lt_or_gt_of_ne hli with h | h
      · simp [ha.1 (show id l < id i from h)]
      · have : j < l := by
          rw [Fin.lt_def] at h ⊢; have : l.val ≠ j.val := fun e => hlj (Fin.ext e); omega
        simp [hb.1 (show id j < id l from this)]
  · simp
end ring

variable {k : Fld} [NumberField k] [IsCMField k]

theorem unitriangular_of_mem_UA {N : ℕ} {u : RamanujanSelberg.G k N} (hu : u ∈ AdelicUpperUnipotent k N) : IsUnitriangularMatrix u.val := by
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.1, hx.2⟩
  | one => exact ⟨fun i j h => Matrix.one_apply_ne (ne_of_lt h).symm, fun i => Matrix.one_apply_eq i⟩
  | mul x y _ _ hx hy => exact isUnitriangularMatrix_mul hx hy
  | inv x _ hx => exact isUnitriangularMatrix_of_left_inverse hx (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])

theorem chi_mul {N : ℕ} (Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix k N) {a b : RamanujanSelberg.G k N} (ha : a ∈ AdelicUpperUnipotent k N) (hb : b ∈ AdelicUpperUnipotent k N) :
    Z.χ (a * b) = Z.χ a * Z.χ b := by
  have h := sd_mul (unitriangular_of_mem_UA ha) (unitriangular_of_mem_UA hb)
  unfold Fix.χ
  have : ∀ x : RamanujanSelberg.G k N, (∑ i, ∑ j, if i.val + 1 = j.val then x.val i j else 0) = sd x.val := fun _ => rfl
  rw [this, this, this, Units.val_mul, h, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem chi_rat {N : ℕ} (Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix k N) (γ : GL (Fin N) k) :
    Z.χ (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ) = 1 := by
  unfold Fix.χ
  have : (∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then
      (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ).val i j else 0) =
      algebraMap k (RamanujanSelberg.Ad k) (∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then γ.val i j else 0) := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [this, Z.triv]; rfl
end ArtinGaloisProofs.NoncontributingOrbits
