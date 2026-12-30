import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.GramMatrixInverse

namespace AbsoluteGrothendieck.ConstantClassPlane.Line
open Matrix
noncomputable section
variable {Λ : Type} [CommRing Λ] {n : Λ → ℝ} {m : ℕ}

theorem exists_basis_adjugate_norm_le (hn : multUltrametricNorm n) {C : ℝ}
    (hL : ∀ N : (Fin m → Λ) → ℝ, (∀ (f : Λ) v, N (f • v) = n f * N v) → (∀ v w, N (v + w) ≤ max (N v) (N w)) →
      (∃ c1 : ℝ, 0 < c1 ∧ ∀ v i, c1 * n (v i) ≤ N v) →
      ∃ G : Matrix (Fin m) (Fin m) Λ, IsUnit G.det ∧ ∀ f : Fin m → Λ,
        (∀ b : ℝ, 0 ≤ b → (∀ i, n (f i) ≤ b) → N (G *ᵥ f) ≤ b) ∧ ∀ i, n (f i) ≤ C * N (G *ᵥ f))
    {V : Matrix (Fin m) (Fin m) Λ} {q : Λ} (hV : V.det ≠ 0) (hq : q ≠ 0) :
    ∃ G Gi : Matrix (Fin m) (Fin m) Λ, G * Gi = 1 ∧ (∀ k j, n q * n ((V.adjugate * G) k j) ≤ n V.det) ∧
      ∀ i k, n ((Gi * V) i k) ≤ |C| * n q := by
  classical
  have hqp := hn.pos q hq
  have hdp := hn.pos _ hV
  let S : (Fin m → Λ) → ℝ := fun v => ⨆ k, n ((V.adjugate *ᵥ v) k)
  have S1 : ∀ v k, n ((V.adjugate *ᵥ v) k) ≤ S v := fun v k =>
    le_ciSup (f := fun k => n ((V.adjugate *ᵥ v) k)) (Set.finite_range _).bddAbove k
  have S0 : ∀ v, 0 ≤ S v := fun v => Real.iSup_nonneg fun k => hn.nn _
  have S2 : ∀ v b, 0 ≤ b → (∀ k, n ((V.adjugate *ᵥ v) k) ≤ b) → S v ≤ b := fun v b hb h => Real.iSup_le h hb
  have hc : 0 < n q / n V.det := div_pos hqp hdp
  obtain ⟨M, hM⟩ := (Set.finite_range (fun x : Fin m × Fin m => n (V x.1 x.2))).bddAbove
  have hM' : ∀ i k, n (V i k) ≤ |M| + 1 := fun i k =>
    (hM ⟨(i, k), rfl⟩).trans ((le_abs_self M).trans (by linarith))
  have hM0 : 0 < |M| + 1 := by positivity
  obtain ⟨G, hG, hGf⟩ := hL (fun v => n q / n V.det * S v) (fun f v => by
      have h1 : S (f • v) = n f * S v := by
        simp only [S, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hn.mul]
        exact (Real.mul_iSup_of_nonneg (hn.nn f) _).symm
      simp only [h1]; ring)
    (fun v w => by
      rw [← mul_max_of_nonneg _ _ hc.le]
      refine mul_le_mul_of_nonneg_left (S2 _ _ (le_max_of_le_left (S0 v)) fun k => ?_) hc.le
      rw [Matrix.mulVec_add, Pi.add_apply]
      exact (hn.add _ _).trans (max_le_max (S1 v k) (S1 w k)))
    ⟨n q / (|M| + 1), div_pos hqp hM0, fun v i => by
      have h1 : V.det * v i = ∑ k, V i k * (V.adjugate *ᵥ v) k := by
        have h2 : V *ᵥ (V.adjugate *ᵥ v) = V.det • v := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact (congrFun h2 i).symm
      have h3 : n V.det * n (v i) ≤ (|M| + 1) * S v := by
        rw [← hn.mul, h1]
        refine ultrametricNorm_sum_le hn _ _ (mul_nonneg hM0.le (S0 v)) fun k _ => ?_
        rw [hn.mul]
        exact mul_le_mul (hM' i k) (S1 v k) (hn.nn _) hM0.le
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hM0 hdp]
      nlinarith [mul_le_mul_of_nonneg_left h3 hqp.le]⟩
  have hs : ∀ j i : Fin m, n ((Pi.single j 1 : Fin m → Λ) i) ≤ 1 := fun j i => by
    rw [Pi.single_apply]
    split_ifs
    · exact hn.one.le
    · rw [hn.zero]; exact zero_le_one
  refine ⟨G, G⁻¹, Matrix.mul_nonsing_inv G hG, fun k j => ?_, fun i k => ?_⟩
  · have h1 := (hGf (Pi.single j 1)).1 1 zero_le_one (hs j)
    have h2 := S1 (G *ᵥ Pi.single j 1) k
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply] at h2
    rw [div_mul_eq_mul_div, div_le_one hdp] at h1
    exact (mul_le_mul_of_nonneg_left h2 hqp.le).trans h1
  · have h1 := (hGf ((G⁻¹ * V) *ᵥ Pi.single k 1)).2 i
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG, Matrix.one_mul] at h1
    have h2 : S (V *ᵥ Pi.single k 1) ≤ n V.det := S2 _ _ hdp.le fun l => by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul, hn.mul]
      exact mul_le_of_le_one_right hdp.le (hs k l)
    have h3 : n q / n V.det * S (V *ᵥ Pi.single k 1) ≤ n q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hdp]
      exact mul_le_mul_of_nonneg_left h2 hqp.le
    rw [Matrix.mulVec_single_one (G⁻¹ * V), Matrix.col_apply] at h1
    exact h1.trans (mul_le_mul (le_abs_self C) h3 (mul_nonneg hc.le (S0 _)) (abs_nonneg C))

end
end AbsoluteGrothendieck.ConstantClassPlane.Line
