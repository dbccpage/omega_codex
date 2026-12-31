import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open Matrix
noncomputable section

variable {Φ : Type} [NormedField Φ] {m R : ℕ}

theorem sum_smul_sum_eq_mulVec_smul (e : Fin m → Fin R → Φ) (W : Matrix (Fin m) (Fin m) Φ) (la : Fin m → Φ) :
    ∑ j, la j • ∑ i, W i j • e i = ∑ i, (W *ᵥ la) i • e i := by
  simp only [Finset.smul_sum, smul_smul, mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem norm_inv_gramMatrix_le (io : Φ →+* Φ) (hio : ∀ x, ‖io x‖ = ‖x‖) (hii : ∀ x, io (io x) = x)
    (e : Fin m → Fin R → Φ) (W M : Matrix (Fin m) (Fin m) Φ) (hW : W.det ≠ 0) (hM : M.det ≠ 0)
    {C P τ E : ℝ} (hC : 0 ≤ C) (hP : 0 < P) (hτ : 0 < τ) (hE : 0 ≤ E)
    (hO : ∀ (la : Fin m → Φ) (k : Fin m), ‖la k‖ * ‖∑ i, W i k • e i‖ ≤ C * ‖∑ j, la j • ∑ i, W i j • e i‖)
    (hlo : ∀ k, P⁻¹ ≤ ‖∑ i, W i k • e i‖)
    (hz : ∀ r0, ∃ (t : Φ) (z : Fin m → Φ), τ ≤ ‖t‖ ∧ (M *ᵥ z = fun i => t * e i r0) ∧
      ‖∑ k, io (z k) • e k‖ ≤ E) (i k : Fin m) :
    ‖(Wᵀ * M * W.map io)⁻¹ i k‖ ≤ (C * P) ^ 2 * τ⁻¹ * E := by
  have hO' : ∀ (la : Fin m → Φ) (k : Fin m), ‖la k‖ ≤ C * P * ‖∑ i, (W *ᵥ la) i • e i‖ := by
    intro la k
    have h1 := hO la k
    rw [sum_smul_sum_eq_mulVec_smul] at h1
    have h2 : ‖la k‖ * P⁻¹ ≤ C * ‖∑ i, (W *ᵥ la) i • e i‖ :=
      (mul_le_mul_of_nonneg_left (hlo k) (norm_nonneg _)).trans h1
    rw [mul_inv_le_iff₀ hP] at h2
    linarith
  set Gr := Wᵀ * M * W.map io with hGr
  have hWi : (W.map io).det ≠ 0 := by
    have : (W.map io).det = io W.det := (io.map_det W).symm
    rw [this]
    exact (map_ne_zero io).2 hW
  have hGd : IsUnit Gr.det := by
    rw [hGr, det_mul, det_mul, det_transpose]
    exact (mul_ne_zero (mul_ne_zero hW hM) hWi).isUnit
  have hla : Gr⁻¹ i ᵥ* Gr = Pi.single i 1 := by
    have := congrFun (nonsing_inv_mul Gr hGd) i
    ext l
    have h2 := congrFun this l
    rw [mul_apply] at h2
    rw [vecMul, dotProduct, h2, one_apply, Pi.single_apply]
    simp [eq_comm]
  have hv : ‖∑ l, (W *ᵥ Gr⁻¹ i) l • e l‖ ≤ C * P * τ⁻¹ * E := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun r0 => ?_
    obtain ⟨t, z, ht, hMz, hzE⟩ := hz r0
    set μ : Fin m → Φ := W⁻¹ *ᵥ fun k => io (z k) with hμ
    have h1 : W *ᵥ μ = fun k => io (z k) := by
      rw [hμ, mulVec_mulVec, mul_nonsing_inv W hW.isUnit, one_mulVec]
    have h2 : z = W.map io *ᵥ fun k => io (μ k) := by
      ext l
      rw [← hii (z l), ← congrFun h1 l]
      simp [mulVec, dotProduct, map_sum]
    have h3 : t * (∑ l, (W *ᵥ Gr⁻¹ i) l • e l) r0 = io (μ i) := by
      have a1 : t * (∑ l, (W *ᵥ Gr⁻¹ i) l • e l) r0 = (W *ᵥ Gr⁻¹ i) ⬝ᵥ (M *ᵥ z) := by
        rw [hMz, Finset.sum_apply, Finset.mul_sum, dotProduct]
        exact Finset.sum_congr rfl fun l _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [a1, ← vecMul_transpose, ← dotProduct_mulVec, h2, mulVec_mulVec, mulVec_mulVec, ← hGr,
        dotProduct_mulVec, hla, single_one_dotProduct]
    have h4 := hO' μ i
    rw [h1] at h4
    have h5 : ‖t‖ * ‖(∑ l, (W *ᵥ Gr⁻¹ i) l • e l) r0‖ ≤ C * P * E := by
      rw [← norm_mul, h3, hio]
      exact h4.trans (by gcongr)
    have h6 : τ * ‖(∑ l, (W *ᵥ Gr⁻¹ i) l • e l) r0‖ ≤ C * P * E :=
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans h5
    rw [← le_inv_mul_iff₀ hτ] at h6
    linarith
  calc _ ≤ _ := hO' (Gr⁻¹ i) k
    _ ≤ C * P * (C * P * τ⁻¹ * E) := by gcongr
    _ = _ := by ring

theorem exists_rescaled_almostOrthogonal_basis (P : Subfield Φ) {π : Φ} (hπ : π ∈ P) {p : ℝ} (hp : 1 < p) (hn : ‖π‖ = p⁻¹)
    (e : Fin m → Fin R → Φ) (he : LinearIndependent Φ e) (V : Matrix (Fin m) (Fin m) Φ) {C : ℝ}
    (h1 : ∀ i k, V i k ∈ P) (h2 : ∀ k, V k k = 1) (h3 : ∀ i k, k < i → V i k = 0)
    (hO : ∀ (la : Fin m → Φ) (k : Fin m), ‖la k‖ * ‖∑ i, V i k • e i‖ ≤ C * ‖∑ j, la j • ∑ i, V i j • e i‖) :
    ∃ W : Matrix (Fin m) (Fin m) Φ, (∀ i k, W i k ∈ P) ∧ W.det ≠ 0 ∧
      (∀ (la : Fin m → Φ) (k : Fin m), ‖la k‖ * ‖∑ i, W i k • e i‖ ≤ C * ‖∑ j, la j • ∑ i, W i j • e i‖) ∧
      ∀ k, p⁻¹ ≤ ‖∑ i, W i k • e i‖ ∧ ‖∑ i, W i k • e i‖ ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hπ0 : π ≠ 0 := by
    rw [← norm_pos_iff, hn]
    positivity
  have hpos : ∀ k, 0 < ‖∑ i, V i k • e i‖ := fun k => norm_pos_iff.2 fun h0 => by
    have := Fintype.linearIndependent_iff.1 he (fun i => V i k) h0 k
    rw [h2] at this
    exact one_ne_zero this
  choose z hz using fun k => exists_mem_Ioc_zpow (hpos k) hp
  have hcol : ∀ k, ∑ i, (V * diagonal fun k => π ^ (z k + 1)) i k • e i = π ^ (z k + 1) • ∑ i, V i k • e i := by
    intro k
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_diagonal, smul_smul, mul_comm]
  refine ⟨V * diagonal fun k => π ^ (z k + 1), fun i k => ?_, ?_, fun la k => ?_, fun k => ?_⟩
  · rw [mul_diagonal]
    exact P.mul_mem (h1 i k) (P.zpow_mem hπ _)
  · rw [det_mul, det_diagonal, det_of_upperTriangular (M := V) (fun i k hik => h3 i k hik)]
    simp only [h2, Finset.prod_const_one, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ hπ0
  · simp only [hcol, smul_smul]
    have := hO (fun j => la j * π ^ (z j + 1)) k
    rwa [norm_smul, ← mul_assoc, ← norm_mul]
  · rw [hcol, norm_smul, norm_zpow, hn, _root_.inv_zpow]
    obtain ⟨a1, a2⟩ := hz k
    have a3 : 0 < p ^ (z k + 1) := zpow_pos hp0 _
    constructor
    · rw [le_inv_mul_iff₀ a3, zpow_add_one₀ hp0.ne', mul_inv_cancel_right₀ hp0.ne']
      exact a1.le
    · rw [inv_mul_le_iff₀ a3, mul_one]
      exact a2

theorem exists_subring_matrix_det_adjugate {A : Type} [CommRing A] (S : Subring A) (M : Matrix (Fin m) (Fin m) A) (hM : ∀ i k, M i k ∈ S) :
    ∃ M' : Matrix (Fin m) (Fin m) S, (∀ i k, (M' i k : A) = M i k) ∧ (M'.det : A) = M.det ∧
      ∀ i k, (M'.adjugate i k : A) = M.adjugate i k := by
  have e : S.subtype.mapMatrix (Matrix.of fun i k => (⟨M i k, hM i k⟩ : S)) = M := by
    ext i k
    rfl
  refine ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, fun _ _ => rfl, ?_, fun i k => ?_⟩
  · have := S.subtype.map_det (Matrix.of fun i k => (⟨M i k, hM i k⟩ : S))
    rw [e] at this
    exact this
  · have := S.subtype.map_adjugate (Matrix.of fun i k => (⟨M i k, hM i k⟩ : S))
    rw [e] at this
    exact congrFun (congrFun this i) k

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
