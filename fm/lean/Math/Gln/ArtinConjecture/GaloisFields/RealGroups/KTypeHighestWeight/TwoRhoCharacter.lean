import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypeHighestWeight.ExteriorUnitaryModel
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
variable {B : Base} (D : Datum B)

def chi (j : DworkFamily.St.Qb →+* ℂ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : ℂ :=
  ∏ p : PositiveRootIndex₂ D j, (k p.1.1 : Matrix (Fin D.N) (Fin D.N) ℂ) p.1.2.1 p.1.2.1 *
    (((k p.1.1)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) p.1.2.2 p.1.2.2

theorem diag_of_tor (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InCompactTorus D k) (ι : D.K →+* ℂ) :
    (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) = Matrix.diagonal (fun a => (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) a a) := by
  ext a b
  by_cases h : a = b
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h, hk.2 ι a b h]

theorem inv_diag_of_tor (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InCompactTorus D k) (ι : D.K →+* ℂ) :
    (((k ι)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) =
      Matrix.diagonal (fun a => (((k ι)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) a a) := by
  rw [inv_unit _ (hk.1 ι).2]
  ext a b
  by_cases h : a = b
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.star_apply, hk.2 ι b a (Ne.symm h)]

theorem adjointAction_torus_apply (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InCompactTorus D k) (X : ComplexLieAlgebraCoordinates D) (ι : D.K →+* ℂ) (x y : Fin D.N) :
    adL D k X ι x y = (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) x x * X ι x y *
      (((k ι)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) y y := by
  rw [adjointAction_apply₃, inv_diag_of_tor D k hk ι, diag_of_tor D k hk ι]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem torus_entry_mul_inv_entry (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InCompactTorus D k) (ι : D.K →+* ℂ) (x : Fin D.N) :
    (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) x x * (((k ι)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) x x = 1 := by
  have h1 : (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) * (((k ι)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 := congrFun (congrFun h1 x) x
  rw [inv_diag_of_tor D k hk ι, diag_of_tor D k hk ι] at h2
  simpa [Matrix.diagonal_mul_diagonal] using h2

theorem adjointAction_torus_rootVector (j : DworkFamily.St.Qb →+* ℂ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InCompactTorus D k) (p : PositiveRootIndex₂ D j) :
    adL D k (rv D j p) = ((k p.1.1 : Matrix (Fin D.N) (Fin D.N) ℂ) p.1.2.1 p.1.2.1 *
      (((k p.1.1)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) p.1.2.2 p.1.2.2) • rv D j p := by
  obtain ⟨⟨q, a, b⟩, hq⟩ := p
  funext ι; ext x y
  rw [adjointAction_torus_apply D k hk]
  simp only [rv, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h1 : ι = q
  · subst h1
    simp only [if_true]
    rcases eq_or_ne x a with rfl | hx <;> rcases eq_or_ne y b with rfl | hy <;>
        simp [Matrix.single_apply, *, Ne.symm] <;> ring
  · by_cases h2 : ι = cj D q
    · have hkc : k ι = k q := by rw [h2]; exact (hk.1 q).1
      simp only [if_neg h1, if_pos h2, hkc]
      rcases eq_or_ne x a with rfl | hx <;> rcases eq_or_ne y b with rfl | hy <;>
        simp [Matrix.single_apply, *, Ne.symm] <;> ring
    · simp [h1, h2]

theorem adjointAction_torus_diagonal (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InCompactTorus D k) (t : T0 D) :
    adL D k (dg D t) = dg D t := by
  funext ι; ext x y
  rw [adjointAction_torus_apply D k hk]
  simp only [dg]
  by_cases h : x = y
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    rw [mul_comm ((k ι : Matrix (Fin D.N) (Fin D.N) ℂ) x x), mul_assoc, torus_entry_mul_inv_entry D k hk, mul_one]
  · simp [Matrix.diagonal_apply_ne _ h]

end ArtinGaloisProofs.KTypeHighestWeight

namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
variable {B : Base} (D : Datum B)

def cw (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) {j : DworkFamily.St.Qb →+* ℂ} (p : PositiveRootIndex₂ D j) : ℂ :=
  (k p.1.1 : Matrix (Fin D.N) (Fin D.N) ℂ) p.1.2.1 p.1.2.1 *
    (((k p.1.1)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) p.1.2.2 p.1.2.2

theorem nvec_eq_zero_of_not_nonempty (j : DworkFamily.St.Qb →+* ℂ) (h : ¬ Nonempty (Fin D.β ≃ PositiveRootIndex₂ D j)) : positiveRootVector D j = 0 := by
  funext m; simp [positiveRootVector, h]

theorem nvec_eq_rv_of_nonempty (j : DworkFamily.St.Qb →+* ℂ) (h : Nonempty (Fin D.β ≃ PositiveRootIndex₂ D j)) :
    positiveRootVector D j = fun m => rv D j (h.some m) := by
  funext m; simp [positiveRootVector, h]

theorem n_eig (j : DworkFamily.St.Qb →+* ℂ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InCompactTorus D k) :
    exteriorPower.map D.β (adL D k) (exteriorPower.ιMulti ℂ D.β (positiveRootVector D j)) =
      chi D j k • exteriorPower.ιMulti ℂ D.β (positiveRootVector D j) := by
  by_cases h : Nonempty (Fin D.β ≃ PositiveRootIndex₂ D j)
  · rw [exteriorPower.map_apply_ιMulti, nvec_eq_rv_of_nonempty D j h]
    have e : (⇑(adL D k) ∘ fun m => rv D j (h.some m)) = fun m => cw D k (h.some m) • rv D j (h.some m) := by
      funext m; simp only [Function.comp_apply]; rw [adjointAction_torus_rootVector D j k hk]; rfl
    rw [e, AlternatingMap.map_smul_univ]
    congr 1
    exact Equiv.prod_comp h.some (fun p => cw D k p)
  · rw [nvec_eq_zero_of_not_nonempty D j h]
    have : exteriorPower.ιMulti ℂ D.β (0 : Fin D.β → ComplexLieAlgebraCoordinates D) = 0 :=
      AlternatingMap.map_coord_zero _ ⟨0, beta_pos D⟩ rfl
    rw [this]; simp

theorem w_eig (j : DworkFamily.St.Qb →+* ℂ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InCompactTorus D k) (t : T0 D) :
    exteriorPower.map (D.β + 1) (adL D k)
        (exteriorPower.ιMulti ℂ (D.β + 1) (Fin.append (positiveRootVector D j) (fun _ : Fin 1 => dg D t))) =
      chi D j k • exteriorPower.ιMulti ℂ (D.β + 1) (Fin.append (positiveRootVector D j) (fun _ : Fin 1 => dg D t)) := by
  by_cases h : Nonempty (Fin D.β ≃ PositiveRootIndex₂ D j)
  · rw [exteriorPower.map_apply_ιMulti, nvec_eq_rv_of_nonempty D j h]
    have e : (⇑(adL D k) ∘ Fin.append (fun m => rv D j (h.some m)) (fun _ : Fin 1 => dg D t)) =
        fun i => (Fin.append (fun m => cw D k (h.some m)) (fun _ : Fin 1 => (1 : ℂ)) i) •
          Fin.append (fun m => rv D j (h.some m)) (fun _ : Fin 1 => dg D t) i := by
      funext i
      refine Fin.addCases (fun m => ?_) (fun m => ?_) i
      · simp only [Function.comp_apply, Fin.append_left]; rw [adjointAction_torus_rootVector D j k hk]; rfl
      · simp only [Function.comp_apply, Fin.append_right, one_smul]; exact adjointAction_torus_diagonal D k hk t
    rw [e, AlternatingMap.map_smul_univ]
    congr 1
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, mul_one]
    exact Equiv.prod_comp h.some (fun p => cw D k p)
  · rw [nvec_eq_zero_of_not_nonempty D j h]
    have : exteriorPower.ιMulti ℂ (D.β + 1) (Fin.append (0 : Fin D.β → ComplexLieAlgebraCoordinates D) (fun _ : Fin 1 => dg D t)) = 0 :=
      AlternatingMap.map_coord_zero _ (Fin.castAdd 1 ⟨0, beta_pos D⟩) (by rw [Fin.append_left]; rfl)
    rw [this]; simp

theorem crd_rv_eq_ite (j : DworkFamily.St.Qb →+* ℂ) (p q : PositiveRootIndex₂ D j) : matrixUnitCoordinate D p.1 (rv D j q) = if p = q then 1 else 0 := by
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨⟨ι, a, b⟩, hp⟩ := p
    simp [matrixCoordinate_apply, rv] <;> rfl
  · rw [if_neg hpq]
    obtain ⟨⟨ι, a, b⟩, hp⟩ := p
    obtain ⟨⟨ι', a', b'⟩, hq⟩ := q
    simp only [matrixCoordinate_apply, rv]
    by_cases h1 : ι = ι'
    · subst h1
      have : ¬ (a' = a ∧ b' = b) := by rintro ⟨rfl, rfl⟩; exact hpq rfl
      rw [if_pos rfl, Matrix.single_apply, if_neg this]
    · have h2 : ¬ ι = cj D ι' := by
        intro e; exact not_phi_conjEmbedding D j ι' hq.1 (e ▸ hp.1)
      simp [h1, h2]

theorem n_ne (j : DworkFamily.St.Qb →+* ℂ) (h : Nonempty (Fin D.β ≃ PositiveRootIndex₂ D j)) :
    exteriorPower.ιMulti ℂ D.β (positiveRootVector D j) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x => WithLp.ofLp (ExteriorPowerUnitaryModel D D.β x) (fun b => (h.some b).1)) h0
  simp only [exteriorPowerUnitaryModel_apply, map_zero] at h1
  rw [exteriorPower.pairingDual_ιMulti_ιMulti, nvec_eq_rv_of_nonempty D j h] at h1
  have e : (Matrix.of fun a b => matrixUnitCoordinate D (h.some b).1 (rv D j (h.some a))) = 1 := by
    ext a b
    rw [Matrix.of_apply, crd_rv_eq_ite, Matrix.one_apply]
    simp [h.some.injective.eq_iff, eq_comm]
  rw [e, Matrix.det_one] at h1
  exact one_ne_zero (h1.trans (by simp))

end ArtinGaloisProofs.KTypeHighestWeight
