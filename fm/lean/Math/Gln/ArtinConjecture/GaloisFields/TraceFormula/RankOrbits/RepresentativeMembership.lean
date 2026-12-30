import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.ActionSurjective
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

theorem sum_first {r : ℕ} (hr : r ≤ N) (f : Fin N → k) (h : ∀ l : Fin N, r ≤ l.val → f l = 0) :
    ∑ l, f l = ∑ l : Fin r, f ⟨l.val, by omega⟩ := by
  symm
  refine Finset.sum_of_injOn (fun l : Fin r => (⟨l.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro x _ y _ hxy
    simp only [Fin.ext_iff] at hxy
    exact Fin.ext hxy
  · intro x _; simp
  · intro l _ hl
    apply h
    by_contra hc
    exact hl ⟨⟨l.val, by omega⟩, by simp, rfl⟩
  · intros; rfl

theorem bar_inv (c : Conj F k) {r : ℕ} {a : Matrix (Fin r) (Fin r) k} (ha : IsUnit a.det) :
    bar c a⁻¹ = (bar c a)⁻¹ :=
  (inv_eq_left_inv (by rw [← ArtinGaloisProofs.ka1.bar_mul, nonsing_inv_mul a ha, ArtinGaloisProofs.ka1.bar_one])).symm

theorem sC_tr (c : Conj F k) {r : ℕ} (a : Matrix (Fin r) (Fin r) k) (i : Fin N) (hi : i.val < r) (l : Fin r)
    (hN : r ≤ N) : sCirc c N r a i ⟨N - r + l.val, by omega⟩ = a⁻¹ ⟨i.val, hi⟩ l := by
  simp only [sCirc, of_apply]
  rw [dif_pos ⟨hi, (by show N - r ≤ N - r + l.val; omega)⟩]
  have e : (⟨N - r + l.val - (N - r), by omega⟩ : Fin r) = l := Fin.ext (by show N - r + l.val - (N - r) = l.val; omega)
  exact congrArg (a⁻¹ ⟨i.val, hi⟩) e

theorem rankRepresentative_bottom_left (c : Conj F k) {r : ℕ} (a : Matrix (Fin r) (Fin r) k) (i : Fin N) (hi : N - r ≤ i.val) (l : Fin r)
    (hN : 2 * r < N) : sCirc c N r a i ⟨l.val, by omega⟩ = bar c a ⟨i.val - (N - r), by omega⟩ l := by
  simp only [sCirc, of_apply]
  rw [dif_neg (by simp; omega), dif_pos ⟨hi, by simp⟩]

theorem mul_sC_right (c : Conj F k) {r : ℕ} (hN : 2 * r < N) (w : Matrix (Fin N) (Fin N) k)
    (a : Matrix (Fin r) (Fin r) k) (i j : Fin N) (hj : N - r ≤ j.val) :
    (w * sCirc c N r a) i j = ∑ l : Fin r, w i ⟨l.val, by omega⟩ * a⁻¹ l ⟨j.val - (N - r), by omega⟩ := by
  rw [mul_apply, sum_first (r := r) (by omega)]
  · refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    simp only [sCirc, of_apply]
    rw [dif_pos ⟨by simp, hj⟩]
  · intro l hl
    rw [sC_zero c a l j (by omega) (by omega) (Or.inr (Or.inr hj)), mul_zero]

theorem bar_sC (c : Conj F k) {r : ℕ} {a : Matrix (Fin r) (Fin r) k} (ha : IsUnit a.det) :
    bar c (sCirc c N r a) = sCirc c N r (bar c a) := by
  refine Matrix.ext fun i j => ?_
  rw [ArtinGaloisProofs.ka1.bar_apply]
  simp only [sCirc, of_apply]
  split_ifs
  · rw [← bar_inv c ha]; rfl
  · rfl
  · exact map_one _
  · exact map_zero _

theorem rankRepresentative_mem_symmetricSpace (c : Conj F k) {r : ℕ} (hN : 2 * r < N) {a : Matrix (Fin r) (Fin r) k} (ha : IsUnit a.det) :
    InSymmetricSpace c (sCirc c N r a) := by
  have hb : IsUnit (bar c a).det := by rw [det_bar]; exact isUnit_iff_ne_zero.mpr (by simpa using ha.ne_zero)
  unfold InSymmetricSpace
  rw [bar_sC c ha]
  refine Matrix.ext fun i j => ?_
  by_cases hj : j.val < r
  · rw [mul_sC_left c hN _ _ i j hj, ArtinGaloisProofs.ka1.bar_bar]
    by_cases hi : i.val < r
    · simp_rw [sC_tr c a i hi _ (by omega)]
      rw [← mul_apply, nonsing_inv_mul a ha]
      by_cases hij : i = j
      · subst hij; simp
      · rw [one_apply_ne hij, one_apply_ne (by simp [Fin.ext_iff]; intro e; exact hij (Fin.ext e))]
    · rw [one_apply_ne (by intro e; subst e; exact hi hj)]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [sC_zero c a i _ (by simp; omega) (by simp; omega) (Or.inr (Or.inr (by simp))), zero_mul]
  by_cases hj2 : j.val < N - r
  · rw [mul_single _ _ i j j (fun l hl => by rw [sC_mid c _ l j (by omega) hj2, if_neg hl, mul_zero]),
      sC_mid c _ j j (by omega) hj2, if_pos rfl, mul_one, sC_mid c a i j (by omega) hj2, one_apply]
  · rw [mul_sC_right c hN _ _ i j (by omega)]
    by_cases hi : N - r ≤ i.val
    · simp_rw [rankRepresentative_bottom_left c a i hi _ hN]
      rw [← mul_apply, mul_nonsing_inv _ hb]
      by_cases hij : i = j
      · subst hij; simp
      · rw [one_apply_ne hij, one_apply_ne (by simp [Fin.ext_iff]; omega)]
    · rw [one_apply_ne (by intro e; subst e; exact hi (by omega))]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [sC_zero c a i _ (by simp; omega) (by simp; omega) (Or.inr (Or.inl (by simp))), zero_mul]

end ArtinGaloisProofs.RankOrbits
