import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FlowProjection
open scoped Matrix Topology
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowProjection
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  (S : Sym G A ι κ)

variable {S}
theorem eq_flowMatrix_of_isD (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (h : p.IsAdjointFlowMatrix D) : D = AdjointFlowMatrix p := by
  funext t; refine mat_ext fun y => ?_
  obtain ⟨Z, hZ, hK⟩ := p.lie y
  have h1 := proj_eq S (h t y Z hZ hK)
  have h2 := proj_eq S (isD p t y Z hZ hK)
  exact h1.symm.trans h2

theorem vecY_injective {y y' : ι → ℝ} (h : noncompactCombination S y = noncompactCombination S y') : y = y' := by
  rw [← proj_vecY S y, h, proj_vecY]

theorem r_inv_mul (x : G) : S.r x⁻¹ * S.r x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem r_mul_inv (x : G) : S.r x * S.r x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

theorem conj_Y {k : G} (hk : k ∈ S.K) (y : ι → ℝ) : S.r k * noncompactCombination S y * S.r k⁻¹ = noncompactCombination S (S.adp k *ᵥ y) := by
  have e : ∀ j, S.r k * (S.Y j).1 * S.r k⁻¹ = ∑ i, S.adp k i j • (S.Y i).1 := fun j => by
    rw [S.adjointNoncompactEq k hk j, mul_assoc, r_mul_inv, mul_one]
  simp only [noncompactCombination, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, e, Finset.smul_sum, smul_smul,
    Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]; simp [mul_comm]

theorem adjointMatrix_mul₃ {k k' : G} (hk : k ∈ S.K) (hk' : k' ∈ S.K) : S.adp (k * k') = S.adp k * S.adp k' := by
  refine mat_ext fun y => vecY_injective (S := S) ?_
  rw [← Matrix.mulVec_mulVec, ← conj_Y (S.K.mul_mem hk hk'), ← conj_Y hk, ← conj_Y hk', mul_inv_rev, map_mul, map_mul]
  simp only [mul_assoc]

theorem commA {m : G} (p : ParabolicData S) (hm : m ∈ p.P) (hmK : m ∈ S.K) : S.r m * p.A0.1 = p.A0.1 * S.r m := by
  have e : (fun t => S.r m * S.r (S.ex p.A0 t)) = fun t => S.r (S.ex p.A0 t) * S.r m := by
    funext t; rw [← map_mul, ← map_mul, p.cen m hm hmK t]
  have h1 := (S.toLG.ex_d p.A0 0).const_mul (S.r m)
  have h2 := (S.toLG.ex_d p.A0 0).mul_const (S.r m)
  rw [e] at h1; have := h1.unique h2
  simpa [S.toLG.ex_zero] using this

theorem adp_mulVec_a_of_mem_parabolic_inf_compact {m : G} (p : ParabolicData S) (hm : m ∈ p.P) (hmK : m ∈ S.K) : S.adp m *ᵥ p.a = p.a := by
  refine vecY_injective (S := S) ?_
  rw [← conj_Y hmK, ← p.hA, commA p hm hmK, mul_assoc, r_mul_inv, mul_one]

theorem adp_transpose_mulVec_a {m : G} (p : ParabolicData S) (hm : m ∈ p.P) (hmK : m ∈ S.K) : (S.adp m)ᵀ *ᵥ p.a = p.a := by
  conv_lhs => rw [← adp_mulVec_a_of_mem_parabolic_inf_compact p hm hmK]
  rw [Matrix.mulVec_mulVec, S.adjointP_orthogonal m hmK, Matrix.one_mulVec]

theorem inCompactLieAlgebra_conj {k : G} (hk : k ∈ S.K) {W : A} (h : InCompactLieAlgebra₂ S W) : InCompactLieAlgebra₂ S (S.r k * W * S.r k⁻¹) := by
  obtain ⟨x, rfl⟩ := h
  refine ⟨fun a => ∑ b, S.adk k a b * x b, ?_⟩
  have e : ∀ b, S.r k * (S.X b).1 * S.r k⁻¹ = ∑ a, S.adk k a b • (S.X a).1 := fun b => by
    rw [S.adjointCompactEq k hk b, mul_assoc, r_mul_inv, mul_one]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, e, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]; simp [mul_comm]

theorem proj_conj {k : G} (hk : k ∈ S.K) {W : A} (hW : W ∈ S.g) :
    proj S (S.r k * W * S.r k⁻¹) = S.adp k *ᵥ proj S W := by
  have h2 := inCompactLieAlgebra_conj hk (inCompactLieAlgebra_sub_vecY_proj S hW)
  rw [mul_sub, sub_mul, conj_Y hk] at h2
  exact proj_eq S h2

theorem Dm_mul_adp_comm (p : ParabolicData S) {m : G} (hm : m ∈ p.P) (hmK : m ∈ S.K) (t : ℝ) :
    AdjointFlowMatrix p t * S.adp m = S.adp m * AdjointFlowMatrix p t := by
  refine mat_ext fun y => ?_
  obtain ⟨Z, hZ, rfl⟩ := lift p y
  have hWg : S.r m * Z.1 * S.r m⁻¹ ∈ S.g := by simpa using S.toLG.ad m⁻¹ Z.1 Z.2
  have hWl := p.adK m hm hmK Z hZ
  have hc : ∀ s, S.r m * S.r (S.ex p.A0 s) = S.r (S.ex p.A0 s) * S.r m := fun s => by
    rw [← map_mul, ← map_mul, p.cen m hm hmK s]
  have hc' : ∀ s, S.r m⁻¹ * S.r (S.ex p.A0 s) = S.r (S.ex p.A0 s) * S.r m⁻¹ := fun s => by
    rw [← map_mul, ← map_mul, p.cen m⁻¹ (p.P.inv_mem hm) (S.K.inv_mem hmK) s]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← proj_conj hmK Z.2, ← key p t ⟨_, hWg⟩ hWl, ← key p t Z hZ,
    ← proj_conj hmK (adjointFlow_mem_lieAlgebra p t Z.2)]
  congr 1
  calc S.r (S.ex p.A0 (-t)) * (S.r m * Z.1 * S.r m⁻¹) * S.r (S.ex p.A0 t)
      = (S.r (S.ex p.A0 (-t)) * S.r m) * Z.1 * (S.r m⁻¹ * S.r (S.ex p.A0 t)) := by simp only [mul_assoc]
    _ = (S.r m * S.r (S.ex p.A0 (-t))) * Z.1 * (S.r (S.ex p.A0 t) * S.r m⁻¹) := by rw [hc, hc']
    _ = S.r m * adA p t Z.1 * S.r m⁻¹ := by simp only [adA, mul_assoc]

theorem indep (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) {q q' k k' : G} (hq : q ∈ p.P) (hq' : q' ∈ p.P)
    (hk : k ∈ S.K) (hk' : k' ∈ S.K) (h : q * k = q' * k') :
    (S.adp k)ᵀ *ᵥ p.a = (S.adp k')ᵀ *ᵥ p.a ∧ (∀ t, q * S.ex p.A0 t * k = q' * S.ex p.A0 t * k') ∧
      ∀ t, (S.adp k)ᵀ * (D t)ᵀ * S.adp k = (S.adp k')ᵀ * (D t)ᵀ * S.adp k' := by
  set m := k' * k⁻¹
  have hmK : m ∈ S.K := S.K.mul_mem hk' (S.K.inv_mem hk)
  have hmq : m = q'⁻¹ * q := by
    simp only [m]; rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h, mul_inv_cancel_right]
  have hmP : m ∈ p.P := hmq ▸ p.P.mul_mem (p.P.inv_mem hq') hq
  have hk'm : k' = m * k := by simp [m]
  have hqm : q = q' * m := by rw [hmq, mul_inv_cancel_left]
  have ha := adjointMatrix_mul₃ (S := S) hmK hk
  rw [← hk'm] at ha
  refine ⟨?_, fun t => ?_, fun t => ?_⟩
  · rw [ha, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, adp_transpose_mulVec_a p hmP hmK]
  · rw [hk'm, hqm, mul_assoc q', p.cen m hmP hmK t]; simp only [mul_assoc]
  · rw [eq_flowMatrix_of_isD p hD, ha]
    have hcm := congrArg Matrix.transpose (Dm_mul_adp_comm p hmP hmK t)
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at hcm
    have ho := S.adjointP_orthogonal m hmK
    calc (S.adp k)ᵀ * (AdjointFlowMatrix p t)ᵀ * S.adp k
        = (S.adp k)ᵀ * ((AdjointFlowMatrix p t)ᵀ * ((S.adp m)ᵀ * S.adp m)) * S.adp k := by rw [ho, Matrix.mul_one]
      _ = (S.adp k)ᵀ * (((S.adp m)ᵀ * (AdjointFlowMatrix p t)ᵀ) * S.adp m) * S.adp k := by rw [hcm]; simp only [Matrix.mul_assoc]
      _ = (S.adp m * S.adp k)ᵀ * (AdjointFlowMatrix p t)ᵀ * (S.adp m * S.adp k) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

theorem compactPart_spec (p : ParabolicData S) (x : G) : x * (p.kk x)⁻¹ ∈ p.P ∧ p.kk x ∈ S.K ∧ x = x * (p.kk x)⁻¹ * p.kk x := by
  have hx := (p.iw x).choose_spec.2.choose_spec.2
  have hP := (p.iw x).choose_spec.1
  have hK := (p.iw x).choose_spec.2.choose_spec.1
  refine ⟨?_, hK, by group⟩
  have e : x * (p.kk x)⁻¹ = (p.iw x).choose := by rw [eq_comm, eq_mul_inv_iff_mul_eq]; exact hx.symm
  rw [e]; exact hP
end FlowProjection
end LocallySymmetricDeRham
