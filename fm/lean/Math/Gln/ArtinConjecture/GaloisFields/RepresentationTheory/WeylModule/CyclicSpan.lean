import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModule.TopGrade
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeylModuleTensorBasis
open ArtinGalois.Fam Matrix

variable {L : Type} [Field L] [CharZero L] {n : ℕ} {c : Fin n → ℕ} {B : ℕ}

theorem coord_lowestWeightVector_eq_zero_of_ne_topGrade (hc : Monotone c) (J : Fin (mm c B) → Fin n) (h : ht J ≠ TopGrade c B) :
    co J (vv (L := L) c B) = 0 := by
  rw [coord_lowestWeightVector]
  by_contra hn
  exact h (eq_topGrade_of_blockMinorProduct_one_ne_zero hc J hn)

theorem Pr_tensorPowerDetRep_vv (hc : Monotone c) (k : ℕ) (g : GL (Fin n) L) :
    GradeProjection L n (mm c B) (TopGrade c B) (tensorPowerDetRep L n (mm c B) k g (vv c B)) =
      (g.val.det ^ (-(k : ℤ)) * ∏ β, (BlockSubmatrix (c := c) (B := B) g.val β).det) • vv c B := by
  refine ext_co fun J => ?_
  rw [coord_gradeProjection, map_smul, smul_eq_mul]
  split_ifs with h
  · rw [coord_tensorPowerDetRep_lowestWeightVector, coord_lowestWeightVector, blockMinorProduct_eq_one_mul_prod_of_topGrade hc J h]
    ring
  · rw [coord_lowestWeightVector_eq_zero_of_ne_topGrade hc J h, mul_zero]

theorem fo_vv_eq_fo_Pr_vv (hc : Monotone c) (y : TensorPowerDetModel L n (mm c B)) :
    fo y (vv c B) = fo (GradeProjection L n (mm c B) (TopGrade c B) y) (vv c B) := by
  rw [tensorForm_eq_sum_coord_mul, tensorForm_eq_sum_coord_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [coord_gradeProjection]
  split_ifs with h
  · rfl
  · rw [coord_lowestWeightVector_eq_zero_of_ne_topGrade hc J h, mul_zero, mul_zero]

theorem lowestWeightVector_ne_zero : vv (L := L) c B ≠ 0 := by
  intro h0
  let I0 : Fin (mm c B) → Fin n := fun q => ((ee c B).symm q).2.1
  have h1 : co I0 (vv (L := L) c B) = 1 := by
    rw [coord_lowestWeightVector, BlockMinorProduct]
    refine Finset.prod_eq_one fun β _ => ?_
    have hI : ∀ p : BlockColumns c B β, I0 (ee c B ⟨β, p⟩) = p.1 := fun p => by
      show (((ee c B).symm (ee c B ⟨β, p⟩)).2.1) = p.1
      rw [Equiv.symm_apply_apply]
    have : BlockMinorMatrix (1 : Matrix (Fin n) (Fin n) L) I0 β = 1 := by
      funext p q
      show (1 : Matrix (Fin n) (Fin n) L) (I0 (ee c B ⟨β, p⟩)) q.1 = (1 : Matrix (BlockColumns c B β) (BlockColumns c B β) L) p q
      rw [hI]
      simp [Matrix.one_apply, Subtype.ext_iff]
    rw [this, Matrix.det_one]
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

theorem tr_tr (g : GL (Fin n) L) : tr (tr g) = g := Units.ext (Matrix.transpose_transpose _)

variable (c B) in
def WW (L : Type) [Field L] (k : ℕ) : Submodule L (TensorPowerDetModel L n (mm c B)) :=
  Submodule.span L (Set.range fun g : GL (Fin n) L => tensorPowerDetRep L n (mm c B) k g (vv c B))

theorem tensorPowerDetRep_mem_WW (k : ℕ) (g : GL (Fin n) L) (x : TensorPowerDetModel L n (mm c B)) (hx : x ∈ WW c B L k) :
    tensorPowerDetRep L n (mm c B) k g x ∈ WW c B L k := by
  refine Submodule.span_induction (p := fun x _ => tensorPowerDetRep L n (mm c B) k g x ∈ WW c B L k) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨h, rfl⟩
    rw [← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span ⟨g * h, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

theorem lowestWeightVector_mem_cyclicSpan (k : ℕ) : vv (L := L) c B ∈ WW c B L k := by
  have : tensorPowerDetRep L n (mm c B) k 1 (vv c B) ∈ WW c B L k := Submodule.subset_span ⟨1, rfl⟩
  simpa using this

theorem eq_bot_or_eq_lowestWeightCyclicSpan_of_stable (hc : Monotone c) (k : ℕ) (hrat : WW c B L k ≤ Submodule.span L ((WW c B L k : Set _) ∩ {x | HasAllRationalCoords x}))
    (S' : Submodule L (TensorPowerDetModel L n (mm c B))) (hS' : S' ≤ WW c B L k)
    (hst : ∀ g, ∀ x ∈ S', tensorPowerDetRep L n (mm c B) k g x ∈ S') : S' = ⊥ ∨ S' = WW c B L k := by
  by_cases hv : vv c B ∈ S'
  · right
    refine le_antisymm hS' (Submodule.span_le.2 ?_)
    rintro _ ⟨g, rfl⟩
    exact hst g _ hv
  · left
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    refine nondeg hrat (hS' hx) fun y hy => ?_
    have hPW : ∀ z ∈ WW c B L k, GradeProjection L n (mm c B) (TopGrade c B) z ∈ Submodule.span L ({vv (L := L) c B} : Set (TensorPowerDetModel L n (mm c B))) := by
      intro z hz
      have : WW c B L k ≤ (Submodule.span L ({vv (L := L) c B} : Set (TensorPowerDetModel L n (mm c B)))).comap (GradeProjection L n (mm c B) (TopGrade c B)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨g, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, Pr_tensorPowerDetRep_vv hc]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      exact this hz
    have hgen : ∀ g : GL (Fin n) L, fo x (tensorPowerDetRep L n (mm c B) k g (vv c B)) = 0 := by
      intro g
      rw [← tr_tr g, ← tensorForm_tensorPowerDetRep_adjoint, fo_vv_eq_fo_Pr_vv hc]
      set z := tensorPowerDetRep L n (mm c B) k (tr g) x
      have hzS : GradeProjection L n (mm c B) (TopGrade c B) z ∈ S' := Pr_mem_of_invariant k hst (hst _ _ hx) _
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hPW z (hS' (hst _ _ hx)))
      by_cases h0 : t = 0
      · rw [← ht, h0, zero_smul]
        simp [tensorForm_eq_sum_coord_mul]
      · exfalso
        apply hv
        have : t⁻¹ • GradeProjection L n (mm c B) (TopGrade c B) z ∈ S' := S'.smul_mem _ hzS
        rwa [← ht, smul_smul, inv_mul_cancel₀ h0, one_smul] at this
    have : WW c B L k ≤ LinearMap.ker (fo x) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, rfl⟩
      exact hgen g
    exact this hy

end ArtinGaloisProofs.WeylModuleTensorBasis
