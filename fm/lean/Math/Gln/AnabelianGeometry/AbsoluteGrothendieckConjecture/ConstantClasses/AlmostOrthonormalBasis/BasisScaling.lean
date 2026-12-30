import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthonormalBasis.IntegralMatrices

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice
open Matrix
noncomputable section

theorem exists_scaled_almost_orthogonal_basis (p m : ℕ) (hp : p.Prime) : ∃ C : ℝ, 0 < C ∧
    ∀ (Φ : Type) [NormedField Φ] [IsUltrametricDist Φ] (N : (Fin m → Φ) → ℝ), ‖(p : Φ)‖ = (p : ℝ)⁻¹ →
    (∀ (c : Φ) v, N (c • v) = ‖c‖ * N v) → (∀ v w, N (v + w) ≤ max (N v) (N w)) →
    (∃ c1 : ℝ, 0 < c1 ∧ ∀ v, c1 * ‖v‖ ≤ N v) →
    ∃ g : Matrix (Fin m) (Fin m) Φ, g.det ≠ 0 ∧
      (∀ (y : Fin m → Φ) (b : ℝ), 0 ≤ b → (∀ k, ‖y k‖ ≤ b) → N (g *ᵥ y) ≤ b) ∧
      ∀ (y : Fin m → Φ) k, ‖y k‖ ≤ C * N (g *ᵥ y) := by
  obtain ⟨C0, hC0, hOr⟩ := Orth.or_main m 0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨p * C0, by positivity, ?_⟩
  intro Φ _ _ N hπ hN1 hN2 hc
  have hli : LinearIndependent Φ (fun i : Fin m => (Pi.single i (1 : Φ) : Fin m → Φ)) := by
    have := (Pi.basisFun Φ (Fin m)).linearIndependent
    rwa [show ⇑(Pi.basisFun Φ (Fin m)) = fun i => Pi.single i 1 from
      funext fun i => Pi.basisFun_apply _ _ i] at this
  obtain ⟨V, -, hV1, hV0, hVo⟩ := hOr Φ m N Empty (fun σ => σ.elim) (fun σ => σ.elim) ⊤ ⊥
    (fun i => Pi.single i 1) hN1 hN2 hc (fun σ => σ.elim) (fun σ => σ.elim) (fun σ => σ.elim)
    (by intro c _ q hq; rw [AddSubgroup.mem_bot] at hq ⊢; rw [hq, mul_zero])
    (fun f ε _ _ => ⟨f, Subfield.mem_top f, by simp⟩) hli (fun σ => σ.elim)
  have hcol : ∀ k, (∑ i, V i k • (Pi.single i 1 : Fin m → Φ)) = fun r => V r k := by
    intro k; funext r; simp [Finset.sum_apply, Pi.single_apply]
  simp only [hcol] at hVo
  obtain ⟨c1, hc1, hcN⟩ := hc
  have hpos : ∀ k, 0 < N (fun r => V r k) := by
    intro k
    have h1 : ‖V k k‖ ≤ ‖fun r => V r k‖ := norm_le_pi_norm (fun r => V r k) k
    rw [hV1, norm_one] at h1
    exact lt_of_lt_of_le (mul_pos hc1 (by linarith)) (hcN _)
  choose s hs using fun k => exists_mem_Ioc_zpow (hpos k) hp1
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin m → Φ, ∀ k, τ k = (p : Φ) ^ (s k + 1) := ⟨_, fun _ => rfl⟩
  have hτn : ∀ k, ‖τ k‖ = ((p : ℝ) ^ (s k + 1))⁻¹ := by
    intro k; rw [hτ, norm_zpow, hπ, _root_.inv_zpow]
  have hτp : ∀ k, 0 < ‖τ k‖ := fun k => by rw [hτn]; positivity
  have hup : ∀ k, ‖τ k‖ * N (fun r => V r k) ≤ 1 := by
    intro k; rw [hτn, inv_mul_le_iff₀ (by positivity), mul_one]; exact (hs k).2
  have hlo : ∀ k, 1 ≤ p * (‖τ k‖ * N (fun r => V r k)) := by
    intro k
    have h1 := (hs k).1
    have h2 : (0 : ℝ) < (p : ℝ) ^ s k := by positivity
    rw [hτn, zpow_add_one₀ hp0.ne']
    have h3 : (p : ℝ) * (((p : ℝ) ^ s k * p)⁻¹ * N (fun r => V r k)) = N (fun r => V r k) / p ^ s k := by
      field_simp
    rw [h3, le_div_iff₀ h2]; linarith
  have hg : ∀ y : Fin m → Φ, (V * diagonal τ) *ᵥ y = ∑ j, (τ j * y j) • fun r => V r j := by
    intro y
    rw [← mulVec_mulVec, mulVec_eq_sum_smul_column]
    simp only [mulVec_diagonal]
  refine ⟨V * diagonal τ, ?_, ?_, ?_⟩
  · rw [det_mul, det_diagonal, Matrix.det_of_isUpperTriangular (fun i j h => hV0 i j h)]
    simp only [hV1, Finset.prod_const_one, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => norm_pos_iff.mp (hτp k)
  · intro y b hb hy
    rw [hg]
    refine Orth.vectorNorm_sum_le hN1 hN2 _ _ hb fun k _ => ?_
    rw [hN1, norm_mul]
    have := mul_le_mul (hup k) (hy k) (norm_nonneg _) zero_le_one
    linarith
  · intro y k
    have h1 := hVo (fun j => τ j * y j) k
    rw [hg]
    rw [norm_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hlo k) (norm_nonneg (y k))
    have h3 := mul_le_mul_of_nonneg_left h1 hp0.le
    linarith

end
end AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice
