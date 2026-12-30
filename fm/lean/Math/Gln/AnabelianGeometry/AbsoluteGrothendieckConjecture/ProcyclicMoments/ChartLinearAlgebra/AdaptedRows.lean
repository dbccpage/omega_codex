import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.AdaptedForms

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments Matrix
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {z : Lat p (Fin h)}

lemma fix_rows (Ω : Matrix (Fin h) (Fin h) ℤ_[p]) (f0 f1 : Fin h) (h01 : f0 ≤ f1)
    (hsmall : ∀ i, i ≤ f1 → i = f0 ∨ i = f1)
    (A0 : Matrix (Fin h) (Fin h) ℤ_[p]) (hdet : IsUnit A0.det) (hg : Good Ω z (A0 f1)) :
    ∃ A : Matrix (Fin h) (Fin h) ℤ_[p], IsUnit A.det ∧ A f0 = A0 f0 ∧ A f1 = A0 f1 ∧
      (∀ i, A i = A0 i ∨ A i = A0 i + A0 f1) ∧ ∀ i, i ≠ f0 → Good Ω z (A i) := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : Fin h → ℤ_[p],
      t = fun i => if i ≤ f1 ∨ Good Ω z (A0 i) then 0 else 1 := ⟨_, rfl⟩
  have ht0 : ∀ i, i ≤ f1 → t i = 0 := fun i hi => by rw [ht]; simp [hi]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin h) (Fin h) ℤ_[p],
      M = 1 + Matrix.of (fun i j => if j = f1 then t i else 0) := ⟨_, rfl⟩
  have hMA : ∀ i, (M * A0) i = A0 i + t i • A0 f1 := by
    intro i; funext j
    rw [hM, Matrix.add_mul, Matrix.one_mul]
    simp [Matrix.mul_apply, ite_mul, Finset.sum_ite_eq']
  have hMdet : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M ?_]
    · apply Finset.prod_eq_one
      intro i _
      rw [hM]
      by_cases hi : i = f1
      · simp [hi, ht0 f1 le_rfl]
      · simp [hi]
    · intro i j hij
      have hij' : i < j := by simpa using hij
      rw [hM]
      by_cases hj : j = f1
      · subst hj; simp [Matrix.one_apply_ne (ne_of_lt hij'), ht0 i hij'.le]
      · simp [Matrix.one_apply_ne (ne_of_lt hij'), hj]
  refine ⟨M * A0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, hMdet, one_mul]; exact hdet
  · rw [hMA, ht0 f0 h01, zero_smul, add_zero]
  · rw [hMA, ht0 f1 le_rfl, zero_smul, add_zero]
  · intro i; rw [hMA]
    by_cases hc : i ≤ f1 ∨ Good Ω z (A0 i)
    · left; rw [ht]; simp [hc]
    · right; rw [ht]; simp [hc]
  · intro i hi; rw [hMA]
    by_cases hi1 : i ≤ f1
    · rcases hsmall i hi1 with e | e
      · exact absurd e hi
      · rw [e, ht0 f1 le_rfl, zero_smul, add_zero]; exact hg
    · by_cases hgi : Good Ω z (A0 i)
      · rw [ht]; simpa [hi1, hgi] using hgi
      · rw [ht]; simp only [hi1, hgi, or_self, if_false, one_smul]
        exact (good_add Ω _ _ hg hgi).2

variable (p) in
theorem adaptedFormMatrix_holds : AdaptedFormMatrix p := by
  intro h hh z w Ω ⟨i0, hi0⟩ hΩ
  obtain ⟨U, hU⟩ := PadicInt.isUnit_iff.mpr hi0
  obtain ⟨ui, hui⟩ : ∃ ui : ℤ_[p], ui = ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := ⟨_, rfl⟩
  have hu : ui * z i0 = 1 := by rw [hui, ← hU]; exact Units.inv_mul U
  set f0 : Fin h := ⟨0, by omega⟩ with hf0
  set f1 : Fin h := ⟨1, by omega⟩ with hf1
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have hle01 : f0 ≤ f1 := by simp [f0, f1, Fin.le_def]
  have hsmall : ∀ i, i ≤ f1 → i = f0 ∨ i = f1 := by
    intro i hi
    simp only [f0, f1, Fin.ext_iff, Fin.le_def] at hi ⊢
    omega
  have hne : (Finset.univ.erase i0).Nonempty := by
    by_cases hi : i0 = f0
    · exact ⟨f1, Finset.mem_erase.mpr ⟨by rw [hi]; exact h01.symm, Finset.mem_univ _⟩⟩
    · exact ⟨f0, Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩⟩
  obtain ⟨k1, hk1m, hk1⟩ := Finset.exists_max_image _ (fun k => ‖bv z i0 ui k ⬝ᵥ w‖) hne
  have hk1i : k1 ≠ i0 := (Finset.mem_erase.mp hk1m).1
  have hmax : ∀ l : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p], l z = 0 → ‖l w‖ ≤ ‖bv z i0 ui k1 ⬝ᵥ w‖ := by
    intro l hl
    rcases form_le l hu hl w with h0 | ⟨k, hk, hle⟩
    · rw [h0]; exact norm_nonneg _
    · exact hle.trans (hk1 k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩))
  have hR : ∀ σ : Equiv.Perm (Fin h), IsUnit ((Matrix.of (bv z i0 ui)).submatrix σ id).det := by
    intro σ
    apply Matrix.isUnit_det_of_right_inverse (B := (bS z i0).submatrix (Equiv.refl (Fin h)) σ)
    have := Matrix.submatrix_mul_equiv (Matrix.of (bv z i0 ui)) (bS z i0) σ (Equiv.refl (Fin h)) σ
    rw [adapted_forms_mul_inverse_eq_one hu, Matrix.submatrix_one_equiv] at this
    exact this
  have hkill : ∀ σ : Equiv.Perm (Fin h), σ f0 = i0 → ∀ i, i ≠ f0 → bv z i0 ui (σ i) ⬝ᵥ z = 0 := by
    intro σ hσ i hi
    apply bv_dotProduct_eq_zero hu
    intro he; apply hi; apply σ.injective; rw [he, hσ]
  obtain ⟨σ1, hσ1, -⟩ := perm_ext (1 : Equiv.Perm (Fin h)) ∅ f0 i0 (by simp)
  rcases hΩ with rfl | ⟨h3, -, hdet⟩
  · obtain ⟨σ, hσ, hσ'⟩ := perm_ext σ1 {f0} f1 k1 (by
      intro j hj
      rw [Finset.mem_singleton] at hj
      rw [hj, hσ1]; exact ⟨h01, Ne.symm hk1i⟩)
    have hσ0 : σ f0 = i0 := by rw [hσ' f0 (Finset.mem_singleton_self _), hσ1]
    refine ⟨(Matrix.of (bv z i0 ui)).submatrix σ id, hR σ, ?_, ?_, ?_, ?_⟩
    · show bv z i0 ui (σ f0) ⬝ᵥ z = 1
      rw [hσ0]; exact bv_self_dotProduct hu
    · intro i hi; exact hkill σ hσ0 i hi
    · intro l hl
      show ‖l w‖ ≤ ‖bv z i0 ui (σ f1) ⬝ᵥ w‖
      rw [hσ]; exact hmax l hl
    · intro i _
      exact ⟨bv z i0 ui i0, bv_self_dotProduct hu, by simp⟩
  · set f2 : Fin h := ⟨2, by omega⟩ with hf2
    have h12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
    have h02 : f0 ≠ f2 := by simp [f0, f2, Fin.ext_iff]
    have hc : ((Finset.univ.erase i0).erase k1).card = h - 2 := by
      rw [Finset.card_erase_of_mem hk1m, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k2, hk2⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase i0).erase k1).card)
    obtain ⟨hk21, hk2m⟩ := Finset.mem_erase.mp hk2
    have hk2i : k2 ≠ i0 := (Finset.mem_erase.mp hk2m).1
    have fin : ∀ (m1 m2 : Fin h) (s : ℤ_[p]), m1 ≠ m2 → m1 ≠ i0 → m2 ≠ i0 →
        Good Ω z (bv z i0 ui m1 + s • bv z i0 ui m2) →
        ‖bv z i0 ui k1 ⬝ᵥ w‖ ≤ ‖(bv z i0 ui m1 + s • bv z i0 ui m2) ⬝ᵥ w‖ →
        ∃ A : Matrix (Fin h) (Fin h) ℤ_[p], IsUnit A.det ∧
          A f0 ⬝ᵥ z = 1 ∧ (∀ i, i ≠ f0 → A i ⬝ᵥ z = 0) ∧
          (∀ l : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p], l z = 0 → ‖l w‖ ≤ ‖A f1 ⬝ᵥ w‖) ∧
          ∀ i, i ≠ f0 → ∃ l' : Fin h → ℤ_[p], l' ⬝ᵥ z = 1 ∧ l' ⬝ᵥ (Ω *ᵥ A i) = 0 := by
      intro m1 m2 s hm12 hm1 hm2 hg hge
      obtain ⟨σ2, hσ2, hσ2'⟩ := perm_ext σ1 {f0} f1 m1 (by
        intro j hj
        rw [Finset.mem_singleton] at hj
        rw [hj, hσ1]; exact ⟨h01, Ne.symm hm1⟩)
      have hσ20 : σ2 f0 = i0 := by rw [hσ2' f0 (Finset.mem_singleton_self _), hσ1]
      obtain ⟨σ, hσ, hσ'⟩ := perm_ext σ2 {f0, f1} f2 m2 (by
        intro j hj
        rw [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with e | e
        · rw [e, hσ20]; exact ⟨h02, Ne.symm hm2⟩
        · rw [e, hσ2]; exact ⟨h12, hm12⟩)
      have hσ0 : σ f0 = i0 := by rw [hσ' f0 (by simp), hσ20]
      have hσ1' : σ f1 = m1 := by rw [hσ' f1 (by simp), hσ2]
      obtain ⟨A0', hA0'⟩ : ∃ B : Matrix (Fin h) (Fin h) ℤ_[p],
          B = (Matrix.of (bv z i0 ui)).submatrix σ id := ⟨_, rfl⟩
      have hrow : ∀ i, A0' i = bv z i0 ui (σ i) := fun i => by rw [hA0']; rfl
      obtain ⟨A0, hA0⟩ : ∃ B : Matrix (Fin h) (Fin h) ℤ_[p],
          B = A0'.updateRow f1 (A0' f1 + s • A0' f2) := ⟨_, rfl⟩
      have hdet0 : IsUnit A0.det := by
        rw [hA0, Matrix.det_updateRow_add_smul_self A0' h12 s, hA0']; exact hR σ
      have hA0f1 : A0 f1 = bv z i0 ui m1 + s • bv z i0 ui m2 := by
        rw [hA0, Matrix.updateRow_self, hrow, hrow, hσ1', hσ]
      have hA0f0 : A0 f0 = bv z i0 ui i0 := by
        rw [hA0, Matrix.updateRow_ne h01, hrow, hσ0]
      have hrowDotZero : ∀ i, i ≠ f0 → A0 i ⬝ᵥ z = 0 := by
        intro i hi
        by_cases hi1 : i = f1
        · rw [hi1, hA0f1, add_dotProduct, smul_dotProduct, bv_dotProduct_eq_zero hu hm1, bv_dotProduct_eq_zero hu hm2, smul_zero,
            add_zero]
        · rw [hA0, Matrix.updateRow_ne hi1, hrow]; exact hkill σ hσ0 i hi
      obtain ⟨A, hAdelicDetProperties, hAf0, hAf1, hAi, hAg⟩ :=
        fix_rows Ω f0 f1 hle01 hsmall A0 hdet0 (hA0f1 ▸ hg)
      refine ⟨A, hAdelicDetProperties, ?_, ?_, ?_, ?_⟩
      · rw [hAf0, hA0f0]; exact bv_self_dotProduct hu
      · intro i hi
        rcases hAi i with e | e
        · rw [e]; exact hrowDotZero i hi
        · rw [e, add_dotProduct, hrowDotZero i hi, hrowDotZero f1 h01.symm, add_zero]
      · intro l hl; rw [hAf1, hA0f1]; exact (hmax l hl).trans hge
      · intro i hi; exact good_sol hu Ω (A i) (hAg i hi)
    by_cases g1 : Good Ω z (bv z i0 ui k1)
    · exact fin k1 k2 0 (Ne.symm hk21) hk1i hk2i (by simpa using g1) (by simp)
    · have g2 : Good Ω z (bv z i0 ui k2) := by
        by_contra g2
        exact not_two_bad Ω hdet (Ne.symm hk21) hk1i hk2i g1 g2
      by_cases hlt : ‖bv z i0 ui k2 ⬝ᵥ w‖ < ‖bv z i0 ui k1 ⬝ᵥ w‖
      · refine fin k1 k2 1 (Ne.symm hk21) hk1i hk2i ?_ ?_
        · rw [one_smul]; exact (good_add Ω _ _ g2 g1).2
        · rw [one_smul, add_dotProduct,
            IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
      · exact fin k2 k1 0 hk21 hk2i hk1i (by simpa using g2) (by simpa using not_lt.mp hlt)

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
