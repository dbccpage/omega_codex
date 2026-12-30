import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.TwistedConjugacyOrbits.MonomialReduction
set_option autoImplicit false
open Matrix ArtinGalois.KA
noncomputable section
namespace ArtinGaloisProofs.ka1
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

lemma bar_add (c : Conj F k) (A B : Matrix (Fin N) (Fin N) k) : bar c (A + B) = bar c A + bar c B :=
  Matrix.map_add _ (map_add c.σ) A B

lemma mono_inv (c : Conj F k) {m : Matrix (Fin N) (Fin N) k} {π : Fin N → Fin N} {t : Fin N → k}
    (hm : ∀ i j, m i j = if j = π i then t i else 0) (hin : InSymmetricSpace c m) (i : Fin N) :
    π (π i) = i ∧ t i * c.σ (t (π i)) = 1 := by
  have e := sum_mul_conj_entry_eq_ite c hin i i
  rw [Finset.sum_eq_single (π i)] at e
  · rw [hm i (π i), if_pos rfl, hm (π i) i] at e
    by_cases h : i = π (π i)
    · rw [if_pos h] at e; exact ⟨h.symm, by simpa using e⟩
    · rw [if_neg h, map_zero, mul_zero] at e; simp at e
  · intro x _ hx; rw [hm i x, if_neg hx, zero_mul]
  · simp

lemma unitri_det {u : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) : IsUnit u.det := by
  have h : u.IsUpperTriangular := fun i j hij => hu.2 i j hij
  rw [Matrix.det_of_isUpperTriangular h]
  simp [hu.1]

lemma exists_moved (c : Conj F k) : ∃ θ : k, c.σ θ ≠ θ := by
  by_contra h
  simp only [ne_eq, not_exists, not_not] at h
  exact c.ne (AlgEquiv.ext fun a => by simpa using h a)

lemma mono_asc (c : Conj F k) {m : Matrix (Fin N) (Fin N) k} {π : Fin N → Fin N} {t : Fin N → k}
    (hm : ∀ i j, m i j = if j = π i then t i else 0) (hin : InSymmetricSpace c m) (hc : IsRelevantOrbit c m)
    (p q : Fin N) (hpq : p.val + 1 = q.val) (hlt : π p < π q) :
    (π q).val = (π p).val + 1 ∧ t (π p) = t (π q) := by
  have hinv : ∀ i, π (π i) = i := fun i => (mono_inv c hm hin i).1
  have ht : ∀ i, t i * c.σ (t (π i)) = 1 := fun i => (mono_inv c hm hin i).2
  have hpq' : p ≠ q := fun e => by rw [e] at hpq; omega
  have hπ : π p ≠ π q := ne_of_lt hlt
  have hpq2 : p < q := by rw [Fin.lt_def]; omega
  have hfix : ∀ x : k, c.σ (x + if (π p).val + 1 = (π q).val then t (π p) * c.σ x * c.σ (t q) else 0) =
      x + if (π p).val + 1 = (π q).val then t (π p) * c.σ x * c.σ (t q) else 0 := by
    intro x
    let Y : Matrix (Fin N) (Fin N) k := of fun a b => if a = p ∧ b = q then x else 0
    let W : Matrix (Fin N) (Fin N) k :=
      of fun a b => if a = π p ∧ b = π q then t (π p) * c.σ x * c.σ (t q) else 0
    have hW : m * bar c Y * bar c m = W := by
      ext a b
      simp only [Matrix.mul_apply, bar, Matrix.map_apply]
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · simp only [Y, W, of_apply, hm, and_self, if_true]
          by_cases ha : a = π p
          · subst ha
            by_cases hb : b = π q
            · subst hb; simp [hinv]
            · simp [hinv, hb]
          · have : p ≠ π a := fun e => ha (by rw [e, hinv])
            simp [ha, this]
        · intro y _ hy; simp [Y, hy]
        · simp
      · intro z _ hz
        apply mul_eq_zero_of_left
        apply Finset.sum_eq_zero; intro y _; simp [Y, hz]
      · simp
    have hU : IsUpperUnitriangular₆ (1 + Y + W) := by
      constructor
      · intro a
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Y, W, of_apply]
        rw [if_neg (fun (h : a = p ∧ a = q) => hpq' (h.1.symm.trans h.2)),
          if_neg (fun (h : a = π p ∧ a = π q) => hπ (h.1.symm.trans h.2))]; ring
      · intro a b hab
        simp only [Matrix.add_apply, Y, W, of_apply]
        rw [Matrix.one_apply_ne (ne_of_lt hab).symm]
        rw [if_neg (fun (h : a = p ∧ b = q) => absurd hpq2 (by rw [← h.1, ← h.2]; exact not_lt.mpr hab.le)),
          if_neg (fun (h : a = π p ∧ b = π q) => absurd hlt (by rw [← h.1, ← h.2]; exact not_lt.mpr hab.le))]; ring
    have hstab : m * bar c (1 + Y + W) = (1 + Y + W) * m := by
      have h1 : m * bar c m = 1 := hin
      have h2 : bar c m * m = 1 := mul_eq_one_comm.mp hin
      rw [← hW, bar_add, bar_add, bar_one, bar_mul, bar_mul, bar_bar, bar_bar]
      calc m * (1 + bar c Y + bar c m * Y * m) = m + m * bar c Y + (m * bar c m) * Y * m := by
            simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
        _ = m + Y * m + m * bar c Y * (bar c m * m) := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]; abel
        _ = (1 + Y + m * bar c Y * bar c m) * m := by
            simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    have hvu : (1 + Y + W)⁻¹ * (1 + Y + W) = 1 := Matrix.nonsing_inv_mul _ (unitri_det hU)
    have heq : (1 + Y + W)⁻¹ * m * bar c (1 + Y + W) = (1 : k) • m := by
      rw [Matrix.mul_assoc, hstab, ← Matrix.mul_assoc, hvu, Matrix.one_mul, one_smul]
    have key := hc (1 + Y + W) (1 + Y + W)⁻¹ 1 hU hvu (by simp) heq
    have hs : superdiagonalSum (1 + Y + W) = x + if (π p).val + 1 = (π q).val then t (π p) * c.σ x * c.σ (t q) else 0 := by
      rw [superdiagonalSum_add, superdiagonalSum_add, superdiagonalSum_one₁₀, superdiagonalSum_single, superdiagonalSum_single, if_pos hpq, zero_add]
    rw [← hs]
    exact (c.fix _).2 key
  obtain ⟨θ, hθ⟩ := exists_moved c
  have hcond : (π p).val + 1 = (π q).val := by
    by_contra h
    have e := hfix θ
    simp only [if_neg h, add_zero] at e
    exact hθ e
  refine ⟨hcond.symm, ?_⟩
  have e1 := hfix 1
  have e2 := hfix θ
  simp only [if_pos hcond, map_add, map_mul, c.inv, map_one, mul_one] at e1 e2
  have hA : t (π p) * c.σ (t q) = 1 := by
    have h3 : (c.σ θ - θ) * (1 - t (π p) * c.σ (t q)) = 0 := by linear_combination e2 - θ * e1
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd (sub_eq_zero.mp h) hθ
    · linear_combination -h
  have hB : t (π q) * c.σ (t q) = 1 := by simpa [hinv] using ht (π q)
  have hne : c.σ (t q) ≠ 0 := by intro h0; rw [h0, mul_zero] at hB; exact zero_ne_one hB
  exact mul_right_cancel₀ hne (hA.trans hB.symm)

end ArtinGaloisProofs.ka1
