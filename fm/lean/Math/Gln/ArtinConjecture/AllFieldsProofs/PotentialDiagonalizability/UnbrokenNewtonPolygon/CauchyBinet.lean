import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
open Matrix

variable {R : Type} [CommRing R]

theorem det_mul_cols {m N : ℕ} (A : Matrix (Fin m) (Fin N) R) (B : Matrix (Fin N) (Fin m) R) :
    (A * B).det = ∑ J : Fin m → Fin N, (A.submatrix id J).det * ∏ k, B (J k) k := by
  simp only [Matrix.det_apply, Matrix.mul_apply, Finset.prod_univ_sum, Finset.smul_sum, Finset.sum_mul,
    Matrix.submatrix_apply, id, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, smul_mul_assoc]

theorem det_mul_cauchyBinet {m N : ℕ} (A : Matrix (Fin m) (Fin N) R) (B : Matrix (Fin N) (Fin m) R) :
    (A * B).det = ∑ S : {s : Finset (Fin N) // s.card = m},
      (A.submatrix id (S.1.orderEmbOfFin S.2)).det * (B.submatrix (S.1.orderEmbOfFin S.2) id).det := by
  classical
  rw [det_mul_cols]
  have hS : ∀ S : {s : Finset (Fin N) // s.card = m}, (A.submatrix id (S.1.orderEmbOfFin S.2)).det *
      (B.submatrix (S.1.orderEmbOfFin S.2) id).det = ∑ σ : Equiv.Perm (Fin m),
        (A.submatrix id (fun k => S.1.orderEmbOfFin S.2 (σ k))).det * ∏ k, B (S.1.orderEmbOfFin S.2 (σ k)) k := by
    intro S
    rw [Matrix.det_apply (B.submatrix _ id), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have e : A.submatrix id (fun k => S.1.orderEmbOfFin S.2 (σ k)) =
        (A.submatrix id (S.1.orderEmbOfFin S.2)).submatrix id σ := rfl
    rw [e, Matrix.det_permute', Units.smul_def, zsmul_eq_mul]
    simp only [Matrix.submatrix_apply, id]
    ring
  simp_rw [hS]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun x : {s : Finset (Fin N) // s.card = m} × Equiv.Perm (Fin m) =>
    fun k => x.1.1.orderEmbOfFin x.1.2 (x.2 k)) ?_ _ _ ?_ (fun x => rfl)
  · rintro ⟨S, σ⟩ ⟨T, τ⟩ hST
    have himg : S.1 = T.1 := by
      have h1 : Finset.univ.image (fun k => S.1.orderEmbOfFin S.2 (σ k)) = S.1 := by
        ext y; constructor
        · rintro hy; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy; exact Finset.orderEmbOfFin_mem _ _ _
        · intro hy
          obtain ⟨j, hj⟩ : ∃ j, S.1.orderEmbOfFin S.2 j = y := by
            have := Finset.range_orderEmbOfFin S.1 S.2
            have hy' : y ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [this]; exact hy
            exact hy'
          exact Finset.mem_image.2 ⟨σ.symm j, Finset.mem_univ _, by simp [hj]⟩
      have h2 : Finset.univ.image (fun k => T.1.orderEmbOfFin T.2 (τ k)) = T.1 := by
        ext y; constructor
        · rintro hy; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy; exact Finset.orderEmbOfFin_mem _ _ _
        · intro hy
          obtain ⟨j, hj⟩ : ∃ j, T.1.orderEmbOfFin T.2 j = y := by
            have := Finset.range_orderEmbOfFin T.1 T.2
            have hy' : y ∈ Set.range (T.1.orderEmbOfFin T.2) := by rw [this]; exact hy
            exact hy'
          exact Finset.mem_image.2 ⟨τ.symm j, Finset.mem_univ _, by simp [hj]⟩
      rw [← h1, ← h2]
      exact congrArg (fun J => Finset.univ.image J) hST
    obtain rfl : S = T := Subtype.ext himg
    refine Prod.ext rfl (Equiv.ext fun k => ?_)
    exact (S.1.orderEmbOfFin S.2).injective (congrFun hST k)
  · intro J hJ
    by_cases hinj : Function.Injective J
    · exfalso; apply hJ
      have hc : (Finset.univ.image J).card = m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let S : {s : Finset (Fin N) // s.card = m} := ⟨Finset.univ.image J, hc⟩
      let g : Fin m → Fin m := fun k => (S.1.orderIsoOfFin S.2).symm ⟨J k, Finset.mem_image_of_mem J (Finset.mem_univ k)⟩
      have hg : ∀ k, S.1.orderEmbOfFin S.2 (g k) = J k := by
        intro k
        rw [← Finset.coe_orderIsoOfFin_apply]
        simp [g]
      have ginj : Function.Injective g := fun a b hab => hinj (by rw [← hg a, ← hg b, hab])
      let σ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj)
      exact ⟨(S, σ), funext fun k => hg k⟩
    · obtain ⟨a, b, hab, hne⟩ : ∃ a b, J a = J b ∧ a ≠ b := by
        simp only [Function.Injective, not_forall] at hinj
        obtain ⟨a, b, h1, h2⟩ := hinj
        exact ⟨a, b, h1, h2⟩
      rw [Matrix.det_zero_of_column_eq hne (fun r => by simp [hab]), zero_mul]

end ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
