import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.CentralHeckeOperators

open RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof
open GeneralLinearForms.Proofs₂.TwistCentralCharacter

section emb
variable {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B)

theorem emb_val {n : ℕ} (g : GL (Fin n) A) :
    ((emb ι g : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) = 1 + ((g : Matrix (Fin n) (Fin n) A) - 1).map ι := rfl

theorem map_prod_fin : ∀ (m : ℕ) (f : Fin (m + 1) → A), ι (∏ i, f i) = ∏ i, ι (f i)
  | 0, f => by simp [Fin.prod_univ_one]
  | m + 1, f => by
    rw [Fin.prod_univ_succ, map_mul, map_prod_fin m (fun i => f i.succ), Fin.prod_univ_succ (fun i => ι (f i))]

theorem det_map_succ (m : ℕ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) A) : (M.map ι).det = ι M.det := by
  simp only [det_apply, map_sum, Units.smul_def, map_zsmul, Matrix.map_apply, map_prod_fin]

theorem det_emb {n : ℕ} (g : GL (Fin n) A) :
    ((emb ι g : GL (Fin n) B) : Matrix (Fin n) (Fin n) B).det = 1 + ι ((g : Matrix (Fin n) (Fin n) A).det - 1) := by
  rcases n with _ | m
  · simp [Matrix.det_isEmpty]
  have he : IsIdempotentElem (ι 1) := by
    show ι 1 * ι 1 = ι 1; rw [← map_mul, one_mul]
  have hl : ∀ x, ι 1 * ι x = ι x := fun x => by rw [← map_mul, one_mul]
  rw [emb_val]
  set X : Matrix (Fin (m + 1)) (Fin (m + 1)) B := 1 + ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) A) - 1).map ι
  have h1 : ι 1 • X = (g : Matrix (Fin (m + 1)) (Fin (m + 1)) A).map ι := by
    ext i j
    simp only [X, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, one_apply, map_sub]
    split_ifs
    · linear_combination hl ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) A) i j) - he.eq
    · simp [hl]
  have h2 : (1 - ι 1) • X = (1 - ι 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) B) := by
    ext i j
    simp only [X, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, one_apply, map_sub]
    split_ifs
    · linear_combination -hl ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) A) i j) + he.eq
    · simp [sub_mul, hl]
  have d1 : ι 1 * X.det = ι (g : Matrix (Fin (m + 1)) (Fin (m + 1)) A).det := by
    have s1 := det_smul X (ι 1); rw [Fintype.card_fin] at s1
    rw [← he.pow_succ_eq m, ← s1, h1, det_map_succ]
  have d2 : (1 - ι 1) * X.det = 1 - ι 1 := by
    have s1 := det_smul X (1 - ι 1); rw [Fintype.card_fin] at s1
    have s2 := det_smul (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) B) (1 - ι 1); rw [Fintype.card_fin, det_one, mul_one] at s2
    rw [← he.one_sub.pow_succ_eq m, ← s1, h2, s2]
  have : X.det = ι 1 * X.det + (1 - ι 1) * X.det := by ring
  rw [this, d1, d2, map_sub]; ring

end emb

end GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof
