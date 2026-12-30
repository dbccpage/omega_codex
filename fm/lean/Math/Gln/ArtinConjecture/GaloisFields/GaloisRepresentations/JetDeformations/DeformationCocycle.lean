import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Obstructions.NewtonMethod
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.JetCocycleConstruction

variable {R : Type} [CommRing R] {n : ℕ}

def mf (X : Matrix (Fin n) (Fin n) (DualNumber R)) : Matrix (Fin n) (Fin n) R := X.map TrivSqZeroExt.fst
def ms (X : Matrix (Fin n) (Fin n) (DualNumber R)) : Matrix (Fin n) (Fin n) R := X.map TrivSqZeroExt.snd

theorem mf_map_mul (X Y : Matrix (Fin n) (Fin n) (DualNumber R)) : mf (X * Y) = mf X * mf Y := by
  ext i j
  simp [mf, Matrix.mul_apply, TrivSqZeroExt.fst_sum]

theorem matrix_dualNumber_snd_mul (X Y : Matrix (Fin n) (Fin n) (DualNumber R)) : ms (X * Y) = mf X * ms Y + ms X * mf Y := by
  ext i j
  simp [mf, ms, Matrix.mul_apply, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib, mul_comm]

theorem matrix_dualNumber_fst_one : mf (1 : Matrix (Fin n) (Fin n) (DualNumber R)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [mf, Matrix.one_apply, h]

theorem matrix_dualNumber_snd_one : ms (1 : Matrix (Fin n) (Fin n) (DualNumber R)) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [ms, h]

theorem matrix_dualNumber_fst_inv (W : GL (Fin n) (DualNumber R)) (r : GL (Fin n) R) (h : mf W.val = r.val) :
    mf (W⁻¹).val = (r⁻¹).val := by
  have e : mf (W⁻¹).val * r.val = 1 := by rw [← h, ← mf_map_mul, Units.inv_mul, matrix_dualNumber_fst_one]
  calc mf (W⁻¹).val = mf (W⁻¹).val * r.val * (r⁻¹).val := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = (r⁻¹).val := by rw [e, one_mul]

theorem matrix_dualNumber_snd_inv (W : GL (Fin n) (DualNumber R)) (r : GL (Fin n) R) (h : mf W.val = r.val) :
    ms (W⁻¹).val = -((r⁻¹).val * ms W.val * (r⁻¹).val) := by
  have e : ms ((W⁻¹).val * W.val) = 0 := by rw [Units.inv_mul, matrix_dualNumber_snd_one]
  rw [matrix_dualNumber_snd_mul, matrix_dualNumber_fst_inv W r h, h] at e
  have e2 : ms (W⁻¹).val * r.val = -((r⁻¹).val * ms W.val) := eq_neg_of_add_eq_zero_right e
  calc ms (W⁻¹).val = ms (W⁻¹).val * r.val * (r⁻¹).val := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = -((r⁻¹).val * ms W.val * (r⁻¹).val) := by rw [e2, Matrix.neg_mul]

theorem adjointAction_of_apply_eq (δ : Qb) (r : G → GL (Fin n) R) {g : G} (h : g δ = δ) (x : Matrix (Fin n) (Fin n) R) :
    adM δ r g x = (r g).val * x * (r g)⁻¹.val := by
  ext i j
  simp only [adM, h, if_true, Matrix.mul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem adjointAction_of_apply_ne (δ : Qb) (r : G → GL (Fin n) R) {g : G} (h : g δ ≠ δ) (x : Matrix (Fin n) (Fin n) R) :
    adM δ r g x = -((r g).val * xᵀ * (r g)⁻¹.val) := by
  ext i j
  simp only [adM, h, if_false, Matrix.mul_apply, smul_eq_mul, Finset.sum_mul, Matrix.neg_apply,
    Matrix.transpose_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem z1_of (δ : Qb) (H : Subgroup G) (W : G → GL (Fin n) (DualNumber R)) (r : G → GL (Fin n) R)
    (hW : IsTwistedGroupHom (chi δ) H W) (hr : ∀ g ∈ H, mf (W g).val = (r g).val) :
    Z1 H (fun g => adM δ r g) (fun g => ms (W g).val * (r g)⁻¹.val) := by
  intro g hg h hh
  have hgh := hr _ (mul_mem hg hh)
  have e := hW g hg h hh
  have cancel : ∀ A B : Matrix (Fin n) (Fin n) R, A * (r (g * h)).val = B * (r (g * h)).val → A = B :=
    fun A B hAB => by
      have := congrArg (· * (r (g * h))⁻¹.val) hAB
      simpa only [mul_assoc, Units.mul_inv, mul_one] using this
  apply cancel
  rw [mul_assoc, Units.inv_mul, mul_one, ← hgh, e]
  by_cases hd : g δ = δ
  · have hc : chi δ g = 1 := if_pos hd
    simp only [hc, th, if_true, Units.val_mul, matrix_dualNumber_snd_mul, mf_map_mul, hr g hg, hr h hh, adjointAction_of_apply_eq δ r hd]
    simp only [Matrix.add_mul, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
    abel
  · have hc : chi δ g = -1 := if_neg hd
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    have t1 : mf (inverseTranspose₆ (W h)).val = ((r h)⁻¹.val)ᵀ := by
      simp only [inverseTranspose₆, mf]
      rw [Matrix.transpose_map, show (W h)⁻¹.val.map TrivSqZeroExt.fst = mf (W h)⁻¹.val from rfl, matrix_dualNumber_fst_inv _ _ (hr h hh)]
    have t2 : ms (inverseTranspose₆ (W h)).val = (-((r h)⁻¹.val * ms (W h).val * (r h)⁻¹.val))ᵀ := by
      simp only [inverseTranspose₆, ms]
      rw [Matrix.transpose_map, show (W h)⁻¹.val.map TrivSqZeroExt.snd = ms (W h)⁻¹.val from rfl, matrix_dualNumber_snd_inv _ _ (hr h hh)]
      rfl
    simp only [hc, th, hne, if_false, Units.val_mul, matrix_dualNumber_snd_mul, mf_map_mul, hr g hg, t1, t2, adjointAction_of_apply_ne δ r hd]
    simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
      mul_assoc, Units.inv_mul_cancel_left]
    abel

end ArtinGaloisProofs.JetCocycleConstruction
