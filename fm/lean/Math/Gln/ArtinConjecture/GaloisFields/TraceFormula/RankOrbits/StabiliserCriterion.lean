import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.StabiliserCommutes
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

theorem mul_sC_left (c : Conj F k) {r : ℕ} (hN : 2 * r < N) (w : Matrix (Fin N) (Fin N) k)
    (a : Matrix (Fin r) (Fin r) k) (i j : Fin N) (hj : j.val < r) :
    (w * sCirc c N r a) i j = ∑ l : Fin r, w i ⟨N - r + l.val, by omega⟩ * bar c a l ⟨j.val, hj⟩ := by
  rw [mul_apply]
  symm
  refine Finset.sum_of_injOn (fun l : Fin r => (⟨N - r + l.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro x _ y _ hxy
    simp only [Fin.ext_iff] at hxy
    exact Fin.ext (by omega)
  · intro x _; simp
  · intro l _ hl
    have hl' : l.val < N - r := by
      by_contra hc
      exact hl ⟨⟨l.val - (N - r), by omega⟩, by simp, by simp only [Fin.ext_iff]; omega⟩
    rw [sC_zero c a l j (by omega) (by omega) (Or.inr (Or.inl hj)), mul_zero]
  · intro l _
    simp only [sCirc, of_apply]
    rw [dif_neg (by omega), dif_pos ⟨by omega, hj⟩]
    congr 3
    exact Fin.ext (by simp)

theorem vec_zero {r : ℕ} {b : Matrix (Fin r) (Fin r) k} (hb : IsUnit b.det) {x : Fin r → k}
    (h : ∀ j, ∑ l, x l * b l j = 0) : x = 0 := by
  have h1 : vecMul x b = 0 := by
    ext j; simp only [vecMul, dotProduct, Pi.zero_apply]; exact h j
  calc x = vecMul (vecMul x b) b⁻¹ := by rw [vecMul_vecMul, mul_nonsing_inv b hb, vecMul_one]
    _ = 0 := by rw [h1, zero_vecMul]

theorem sC_low (c : Conj F k) {r : ℕ} (hN : 2 * r < N) (a : Matrix (Fin r) (Fin r) k) (i j : Fin r) :
    sCirc c N r a ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩ = bar c a i j :=
  congrFun (congrFun (ll_sCirc_eq_bar c r hN a) i) j

theorem st_of_eq (c : Conj F k) {r : ℕ} (hN : 2 * r < N) {w : Matrix (Fin N) (Fin N) k} (hw : IsRankSectionMatrix N r w)
    {a a' : Matrix (Fin r) (Fin r) k} (ha : IsUnit a.det) {z : k}
    (h : w * sCirc c N r a = z • (sCirc c N r a' * bar c w)) : z = 1 ∧ a = a' ∧ IsInUnipotentStabiliser₂ c N r w := by
  obtain ⟨hu, hc, hr⟩ := hw
  have E : ∀ i j, (w * sCirc c N r a) i j = z * (sCirc c N r a' * bar c w) i j := fun i j => by rw [h]; rfl
  have Lmid : ∀ i j : Fin N, r ≤ j.val → j.val < N - r → (w * sCirc c N r a) i j = w i j := fun i j hj1 hj2 => by
    rw [mul_single _ _ i j j (fun l hl => by rw [sC_mid c a l j hj1 hj2, if_neg hl, mul_zero]),
      sC_mid c a j j hj1 hj2, if_pos rfl, mul_one]
  have Rmid : ∀ i j : Fin N, r ≤ i.val → i.val < N - r → (sCirc c N r a' * bar c w) i j = c.σ (w i j) :=
    fun i j hi1 hi2 => by
      rw [mul_single _ _ i j i (fun l hl => by rw [rankRepresentative_middle_row c a' i l hi1 hi2, if_neg (Ne.symm hl), zero_mul]),
        rankRepresentative_middle_row c a' i i hi1 hi2, if_pos rfl, one_mul]; rfl
  have Rlow : ∀ i j : Fin N, j.val < r → (sCirc c N r a' * bar c w) i j = sCirc c N r a' i j := fun i j hj => by
    rw [mul_single _ _ i j j (fun l hl => ?_)]
    · show sCirc c N r a' i j * c.σ (w j j) = _
      rw [hu.1 j, map_one, mul_one]
    · show sCirc c N r a' i l * c.σ (w l j) = 0
      rw [hc l j hl hj, map_zero, mul_zero]
  have hz : z = 1 := by
    have e := E ⟨r, by omega⟩ ⟨r, by omega⟩
    rw [Lmid _ _ (le_refl _) (by simp; omega), Rmid _ _ (le_refl _) (by simp; omega), hu.1, map_one, mul_one] at e
    exact e.symm
  subst hz
  have hCD : ∀ (i : Fin N) (l : Fin r), i.val < N - r → w i ⟨N - r + l.val, by omega⟩ = 0 := by
    intro i l hi
    have hb : IsUnit (bar c a).det := by
      rw [det_bar]; exact isUnit_iff_ne_zero.mpr (by simpa using ha.ne_zero)
    have hx := vec_zero hb (x := fun l : Fin r => w i ⟨N - r + l.val, by omega⟩) (fun j => by
      have e := E i ⟨j.val, by omega⟩
      rw [mul_sC_left c hN w a i ⟨j.val, by omega⟩ j.isLt, Rlow _ _ j.isLt,
        sC_zero c a' i _ (by simp; omega) (by simp; omega) (Or.inr (Or.inl j.isLt)), mul_zero] at e
      simpa using e)
    exact congrFun hx l
  have hB : ∀ i j : Fin N, i.val < r → r ≤ j.val → j.val < N - r → w i j = 0 := by
    intro i j hi hj1 hj2
    have e := E i j
    rw [Lmid _ _ hj1 hj2, one_mul, mul_apply] at e
    rw [e]
    refine Finset.sum_eq_zero fun l _ => ?_
    show sCirc c N r a' i l * c.σ (w l j) = 0
    by_cases hl : N - r ≤ l.val
    · rw [hr l j (fun e => by subst e; omega) hl, map_zero, mul_zero]
    · rw [sC_zero c a' i l (by omega) (by omega) (ne_or_out i l (by omega)), zero_mul]
  have hmid : ∀ i j : Fin N, r ≤ i.val → i.val < N - r → r ≤ j.val → j.val < N - r → c.σ (w i j) = w i j := by
    intro i j hi1 hi2 hj1 hj2
    have e := E i j
    rw [Lmid _ _ hj1 hj2, Rmid _ _ hi1 hi2, one_mul] at e
    exact e.symm
  have hzero : ∀ i j : Fin N, i ≠ j → ¬ (r ≤ i.val ∧ i.val < N - r ∧ r ≤ j.val ∧ j.val < N - r) → w i j = 0 := by
    intro i j hij hnm
    by_cases hj : j.val < r
    · exact hc i j hij hj
    by_cases hi3 : N - r ≤ i.val
    · exact hr i j hij hi3
    by_cases hj3 : N - r ≤ j.val
    · have := hCD i ⟨j.val - (N - r), by omega⟩ (by omega)
      rwa [show (⟨N - r + (j.val - (N - r)), by omega⟩ : Fin N) = j from Fin.ext (by simp; omega)] at this
    · exact hB i j (by omega) (by omega) (by omega)
  refine ⟨rfl, ?_, ⟨hu, hc, hr⟩, fun i j hij hh => hzero i j hij (by omega), fun i j => ?_⟩
  · ext i j
    have e := E ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩
    rw [Rlow _ _ (by simp), one_mul, sC_low c hN a' i j,
      mul_single _ _ _ _ ⟨N - r + i.val, by omega⟩ (fun l hl => by rw [hr _ l (Ne.symm hl) (by simp), zero_mul]),
      hu.1, one_mul, sC_low c hN a i j] at e
    exact c.σ.injective e
  · by_cases hij : i = j
    · subst hij; rw [hu.1, map_one]
    by_cases hm : r ≤ i.val ∧ i.val < N - r ∧ r ≤ j.val ∧ j.val < N - r
    · exact hmid i j hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
    · rw [hzero i j hij hm, map_zero]

end ArtinGaloisProofs.RankOrbits
