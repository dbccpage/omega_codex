import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.InvariantFrame.InvariantNorm

namespace AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open Matrix
noncomputable section

theorem exists_zpow_norm_mul_le_one {K : Type} [NontriviallyNormedField K] {p : ℕ} (hp : 1 < p) (hn : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {x : ℝ} (hx : 0 < x) : ∃ z : ℤ, ‖(p : K) ^ z‖ * x ≤ 1 ∧ 1 ≤ (p : ℝ) * (‖(p : K) ^ z‖ * x) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨z, h1, h2⟩ := exists_mem_Ioc_zpow hx hp'
  have hz : (0 : ℝ) < (p : ℝ) ^ (z + 1) := zpow_pos hp0 _
  refine ⟨z + 1, ?_, ?_⟩
  · rw [norm_zpow, hn, _root_.inv_zpow, inv_mul_le_iff₀ hz]; simpa using h2
  · rw [norm_zpow, hn, _root_.inv_zpow, mul_left_comm, le_inv_mul_iff₀ hz, zpow_add_one₀ hp0.ne']
    nlinarith

theorem exists_bounded_matrix_coboundary (hO : Orth_Cut) (p m : ℕ) (hp : 1 < p) (A C : ℝ) (hC : 0 ≤ C) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ (K Γ : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [Group Γ] [MulSemiringAction Γ K]
      (c : Γ → Matrix (Fin m) (Fin m) K) (g0 : Matrix (Fin m) (Fin m) K), ‖(p : K)‖ = (p : ℝ)⁻¹ → AxLemmaProperty K Γ A →
    (∀ (σ : Γ) (a : K), ‖σ • a‖ = ‖a‖) → (∀ σ i k, ‖c σ i k‖ ≤ C) → c 1 = 1 →
    (∀ σ τ, c (σ * τ) = c σ * (c τ).map (fun a => σ • a)) → g0.det ≠ 0 →
    (∀ σ, c σ * g0.map (fun a => σ • a) = g0) →
    ∃ B B' : Matrix (Fin m) (Fin m) K, B * B' = 1 ∧ (∀ i k, ‖B i k‖ ≤ 1) ∧ (∀ i k, ‖B' i k‖ ≤ M) ∧
      ∀ σ, c σ * B.map (fun a => σ • a) = B := by
  obtain ⟨C', hC', hO⟩ := hO m A
  refine ⟨max 1 (p * C' * C), le_max_left _ _, ?_⟩
  intro K Γ _ _ _ _ c g0 hn hAx hiso hb h1 hm hdet hg0
  obtain ⟨N, hN1, hN2, hN3, hN4, hN5⟩ := exists_norm_invariant_cocycleSemilinearMap c hC hiso hb h1 hm
  have hli : LinearIndependent K g0.col :=
    Matrix.linearIndependent_cols_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet))
  have hfix : ∀ σ i, cocycleSemilinearMap c σ (g0.col i) = g0.col i := by
    intro σ i; ext r
    exact congrFun (congrFun (hg0 σ) r) i
  obtain ⟨V, hVP, hV1, -, hV⟩ := hO K m N Γ (fun σ => MulSemiringAction.toRingHom Γ K σ) (cocycleSemilinearMap c)
    (FixedPoints.subfield Γ K) ⊥ g0.col hN1 hN2 ⟨1, one_pos, fun v => by simpa using hN3 v⟩
    (fun σ a v => cocycleSemilinearMap_smul c σ a v) hN5
    (fun σ a ha => by
      have : σ • a = a := ha σ
      simp [this])
    (fun a _ q hq => by rw [AddSubgroup.mem_bot] at hq ⊢; simp [hq])
    (fun f ε _ hf => by
      obtain ⟨f0, h1, h2⟩ := hAx f ε (fun σ => by
        obtain ⟨q, hq, h⟩ := hf σ
        rw [AddSubgroup.mem_bot] at hq
        simpa [hq] using h)
      exact ⟨f0, h1, h2⟩) hli hfix
  obtain ⟨b, hbdef⟩ : ∃ b : Fin m → Fin m → K, ∀ k, b k = ∑ i, V i k • g0.col i := ⟨_, fun _ => rfl⟩
  simp only [← hbdef] at hV
  have hbfix : ∀ σ k, cocycleSemilinearMap c σ (b k) = b k := by
    intro σ k
    rw [hbdef, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cocycleSemilinearMap_smul, hfix, show σ • V i k = V i k from hVP i k σ]
  have hbpos : ∀ k, 0 < N (b k) := by
    intro k
    refine lt_of_lt_of_le (norm_pos_iff.mpr fun h0 => ?_) (hN3 _)
    rw [hbdef] at h0
    have := Fintype.linearIndependent_iff.mp hli (fun i => V i k) h0 k
    rw [hV1] at this; exact one_ne_zero this
  choose z hz1 hz2 using fun k => exists_zpow_norm_mul_le_one hp hn (hbpos k)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin m) (Fin m) K, ∀ r k, B r k = (((p : K) ^ z k) • b k) r :=
    ⟨Matrix.of fun r k => _, fun _ _ => rfl⟩
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hest : ∀ (la : Fin m → K) k, ‖la k‖ ≤ p * C' * N (B *ᵥ la) := by
    intro la k
    have e : B *ᵥ la = ∑ j, (la j * (p : K) ^ z j) • b j := by
      ext r
      simp only [Matrix.mulVec, dotProduct, hB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 := hV (fun j => la j * (p : K) ^ z j) k
    rw [← e, norm_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left (hz2 k) (norm_nonneg (la k))
    have h4 := mul_le_mul_of_nonneg_left h2 hp0
    nlinarith
  have hN0 : N 0 = 0 := by simpa using hN1 0 0
  have hu : IsUnit B := by
    refine Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw => ?_
    ext k
    have := hest (v - w) k
    rw [Matrix.mulVec_sub, hvw, sub_self, hN0, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  refine ⟨B, B⁻¹, hinv, fun r k => ?_, fun i k => ?_, fun σ => ?_⟩
  · rw [hB]
    exact (norm_le_pi_norm _ r).trans ((hN3 _).trans (by rw [hN1]; exact hz1 k))
  · have h2 := hest (B⁻¹ *ᵥ Pi.single k 1) i
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h2
    have h3 := hN4 (Pi.single k 1)
    rw [Pi.norm_single, norm_one, mul_one] at h3
    refine le_trans ?_ (le_max_right _ _)
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hp0 hC'.le)
    simpa using h2.trans h4
  · ext r k
    have h2 : cocycleSemilinearMap c σ (((p : K) ^ z k) • b k) = ((p : K) ^ z k) • b k := by
      rw [cocycleSemilinearMap_smul, hbfix]
      congr 1
      exact (map_zpow₀ (MulSemiringAction.toRingHom Γ K σ) _ _).trans (by rw [map_natCast])
    rw [hB, ← h2]
    simp only [Matrix.mul_apply, Matrix.map_apply, hB, cocycleSemilinearMap_apply, Matrix.mulVec, dotProduct]

end
end AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
