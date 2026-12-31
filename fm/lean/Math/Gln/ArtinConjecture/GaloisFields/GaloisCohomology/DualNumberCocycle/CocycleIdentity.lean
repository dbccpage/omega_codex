import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CountingLemmas
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.LevelField
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
namespace ArtinGaloisProofs.DualNumberCocycleExtraction

section mat
variable {n : ℕ} {E : Type} [Field E]

lemma fst_mul (A B : Matrix (Fin n) (Fin n) (DualNumber E)) :
    (A * B).map TrivSqZeroExt.fst = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.fst := by
  ext i j
  simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum]

lemma snd_mul (A B : Matrix (Fin n) (Fin n) (DualNumber E)) :
    (A * B).map TrivSqZeroExt.snd = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.snd +
      A.map TrivSqZeroExt.snd * B.map TrivSqZeroExt.fst := by
  ext i j
  simp [Matrix.mul_apply, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib, mul_comm]

lemma fst_one : (1 : Matrix (Fin n) (Fin n) (DualNumber E)).map TrivSqZeroExt.fst = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma snd_one : (1 : Matrix (Fin n) (Fin n) (DualNumber E)).map TrivSqZeroExt.snd = 0 := by
  ext i j
  by_cases h : i = j <;> simp [h]

lemma cancel {X R Ri Y : Matrix (Fin n) (Fin n) E} (h : Ri * R = 1) : X * Ri * (R * Y) = X * Y := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ri, h, Matrix.one_mul]

end mat

section key
variable {n : ℕ} {E : Type} [Field E]

lemma inv_parts {D : GL (Fin n) (DualNumber E)} {R Ri : Matrix (Fin n) (Fin n) E}
    (hR : (Matrix.map D.val TrivSqZeroExt.fst) = R) (h1 : R * Ri = 1) :
    (Matrix.map (D⁻¹).val TrivSqZeroExt.fst) = Ri ∧ (Matrix.map (D⁻¹).val TrivSqZeroExt.snd) = -(Ri * (Matrix.map D.val TrivSqZeroExt.snd) * Ri) := by
  have e1 : (D⁻¹).val * D.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e2 : D.val * (D⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have f1 := congrArg (fun X => Matrix.map X TrivSqZeroExt.fst) e1
  simp only [fst_mul, fst_one, hR] at f1
  have hf : (Matrix.map (D⁻¹).val TrivSqZeroExt.fst) = Ri := by
    calc (Matrix.map (D⁻¹).val TrivSqZeroExt.fst) = (Matrix.map (D⁻¹).val TrivSqZeroExt.fst) * (R * Ri) := by rw [h1, Matrix.mul_one]
      _ = Ri := by rw [← Matrix.mul_assoc, f1, Matrix.one_mul]
  refine ⟨hf, ?_⟩
  have s2 := congrArg (fun X => Matrix.map X TrivSqZeroExt.snd) e2
  simp only [snd_mul, snd_one, hR, hf] at s2
  have hRi : Ri * R = 1 := mul_eq_one_comm.1 h1
  calc (Matrix.map (D⁻¹).val TrivSqZeroExt.snd) = Ri * (R * (Matrix.map (D⁻¹).val TrivSqZeroExt.snd)) := by rw [← Matrix.mul_assoc, hRi, Matrix.one_mul]
    _ = Ri * (R * (Matrix.map (D⁻¹).val TrivSqZeroExt.snd) + (Matrix.map D.val TrivSqZeroExt.snd) * Ri) - Ri * ((Matrix.map D.val TrivSqZeroExt.snd) * Ri) := by
        rw [Matrix.mul_add]; abel
    _ = -(Ri * (Matrix.map D.val TrivSqZeroExt.snd) * Ri) := by rw [s2, Matrix.mul_zero, zero_sub, Matrix.mul_assoc]

lemma cocycle_key {δ : Qb} {H : Subgroup G} {D : G → GL (Fin n) (DualNumber E)} (hD : IsTwistedGroupHom (chi δ) H D)
    {R Ri : G → Matrix (Fin n) (Fin n) E} (hR : ∀ g ∈ H, (Matrix.map (D g).val TrivSqZeroExt.fst) = R g)
    (h1 : ∀ g ∈ H, R g * Ri g = 1) {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    (Matrix.map (D (g * h)).val TrivSqZeroExt.snd) * Ri (g * h) = (Matrix.map (D g).val TrivSqZeroExt.snd) * Ri g +
      R g * (if g δ = δ then (Matrix.map (D h).val TrivSqZeroExt.snd) * Ri h else -((Matrix.map (D h).val TrivSqZeroExt.snd) * Ri h)ᵀ) * Ri g := by
  have hgh : g * h ∈ H := H.mul_mem hg hh
  have hr : ∀ g ∈ H, Ri g * R g = 1 := fun g hg => mul_eq_one_comm.1 (h1 g hg)
  set T := (Matrix.map (D g).val TrivSqZeroExt.snd) * Ri g +
      R g * (if g δ = δ then (Matrix.map (D h).val TrivSqZeroExt.snd) * Ri h else -((Matrix.map (D h).val TrivSqZeroExt.snd) * Ri h)ᵀ) * Ri g with hT
  suffices hs : (Matrix.map (D (g * h)).val TrivSqZeroExt.snd) = T * R (g * h) by
    rw [hs, Matrix.mul_assoc, h1 _ hgh, Matrix.mul_one]
  have e := hD g hg h hh
  by_cases hd : g δ = δ
  · have c1 : chi δ g = 1 := by simp [chi, hd]
    rw [c1] at e
    simp only [th, if_true] at e
    have ev : (D (g * h)).val = (D g).val * (D h).val := by rw [e, Units.val_mul]
    have hf : R (g * h) = R g * R h := by rw [← hR _ hgh, ev, fst_mul, hR _ hg, hR _ hh]
    rw [ev, snd_mul, hR _ hg, hR _ hh, hf, hT, if_pos hd]
    simp only [Matrix.add_mul]
    rw [cancel (hr g hg), Matrix.mul_assoc (R g), Matrix.mul_assoc (R g), cancel (hr g hg), Matrix.mul_assoc _ (Ri h) (R h), hr h hh, Matrix.mul_one]
    abel
  · have c1 : chi δ g = -1 := by simp [chi, hd]
    have ne : ((-1 : ℤˣ) = 1) = False := by simp
    rw [c1] at e
    simp only [th, ne, if_false] at e
    have ev : (D (g * h)).val = (D g).val * ((D h)⁻¹.val)ᵀ := by rw [e, Units.val_mul]; rfl
    obtain ⟨qf, qs⟩ := inv_parts (hR h hh) (h1 h hh)
    have hf : R (g * h) = R g * (Ri h)ᵀ := by
      rw [← hR _ hgh, ev, fst_mul, hR _ hg, Matrix.transpose_map, qf]
    rw [ev, snd_mul, hR _ hg, Matrix.transpose_map, Matrix.transpose_map, qf, qs, hf, hT, if_neg hd]
    simp only [Matrix.add_mul, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_neg, Matrix.neg_mul]
    rw [cancel (hr g hg), Matrix.mul_assoc (R g), Matrix.mul_assoc (R g), cancel (hr g hg)]
    simp only [Matrix.mul_assoc]
    abel
end key
end ArtinGaloisProofs.DualNumberCocycleExtraction
