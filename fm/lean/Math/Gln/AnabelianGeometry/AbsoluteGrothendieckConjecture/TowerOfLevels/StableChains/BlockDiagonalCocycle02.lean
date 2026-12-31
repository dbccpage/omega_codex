import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.SemilinearMatrices.Main02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.BlockCompatibility

namespace AbsoluteGrothendieck.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

theorem sc_blocks {Γ : Type} [Group Γ] {m n : ℕ} (ι : Fin m ↪ Fin n) (σ : Γ →* padicAbsGaloisGroup p) (Γ' : Subgroup Γ)
    [Γ'.Normal] [Γ'.FiniteIndex] (N1 : Γ → Matrix (Fin n) (Fin n) ℂ_[p])
    (hc : ∀ e e', N1 (e * e') = N1 e * (N1 e').map (σ e • ·)) (h1 : ∀ e ∈ Γ', N1 e = 1)
    (h0 : ∀ e a j, j ∉ Set.range ι → N1 e (ι a) j = 0) (hint : ∀ e a a', ‖N1 e (ι a) (ι a')‖ ≤ 1) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ_[p]) (N : Γ → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnit P.det ∧
      (∀ a j, P (ι a) j = if j = ι a then 1 else 0) ∧ (∀ e ∈ Γ', ∀ i j, σ e • P i j = P i j) ∧
      (∀ e i j, ‖N e i j‖ ≤ 1) ∧ (∀ e l j, (l ∈ Set.range ι ↔ j ∉ Set.range ι) → N e l j = 0) ∧
      ∀ e, P * N1 e = N e * P.map (σ e • ·) := by
  classical
  let q : Fin m ⊕ {j : Fin n // j ∉ Set.range ι} ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective ι ι.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range ι))
  have q1 : ∀ a, q (Sum.inl a) = ι a := fun a => rfl
  have q2 : ∀ j, q (Sum.inr j) = j.1 := fun j => rfl
  obtain ⟨T, hT⟩ : ∃ T : Γ → Matrix _ _ ℂ_[p], ∀ e, T e = (N1 e).submatrix q q := ⟨_, fun _ => rfl⟩
  have hb : ∀ e, T e = fromBlocks (T e).toBlocks₁₁ 0 (T e).toBlocks₂₁ (T e).toBlocks₂₂ := fun e => by
    ext (i | i) (j | j)
    · rfl
    · rw [hT]; exact h0 e i j.1 j.2
    · rfl
    · rfl
  have hz : ∀ (e : Γ) (α β : Type), (0 : Matrix α β ℂ_[p]).map (σ e • ·) = 0 := fun e α β => by
    ext i j; exact padicAbsGalois_smul_zero₂ _
  have ho : ∀ e : Γ, (1 : Matrix (Fin m) (Fin m) ℂ_[p]).map (σ e • ·) = 1 := fun e =>
    Matrix.map_one _ (padicAbsGalois_smul_zero₂ _) (padicAbsGalois_smul_one _)
  have hcT : ∀ e e', T (e * e') = T e * (T e').map (σ e • ·) := fun e e' => by
    rw [hT, hT, hT, hc, ← Matrix.submatrix_mul_equiv _ _ _ q _]
    rfl
  have hcB := fun e e' => by
    have h := hcT e e'
    rw [hb (e * e'), hb e, hb e', fromBlocks_map, fromBlocks_multiply, hz, fromBlocks_inj] at h
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h
    exact h
  obtain ⟨Y, Q, B', hQ, hfix, hB', hrel⟩ := SemilinearMatrices₂.exists_integral_semilinear_block_cocycle σ Γ' (fun e => (T e).toBlocks₁₁)
    (fun e => (T e).toBlocks₂₁) (fun e => (T e).toBlocks₂₂) (fun e e' => (hcB e e').1)
    (fun e e' => (hcB e e').2.2.2) (fun e e' => (hcB e e').2.2.1) fun e he => by
      have h := hb e
      have h' : T e = 1 := by rw [hT, h1 e he, Matrix.submatrix_one_equiv]
      rw [h', ← fromBlocks_one, fromBlocks_inj] at h
      simp only [h']
      rw [← fromBlocks_one]
      exact ⟨rfl, rfl, rfl⟩
  refine ⟨(fromBlocks 1 0 Y Q).submatrix q.symm q.symm,
    fun e => (fromBlocks (T e).toBlocks₁₁ 0 0 (B' e)).submatrix q.symm q.symm, ?_, fun a j => ?_,
    fun e he i j => ?_, fun e i j => ?_, fun e l j h => ?_, fun e => ?_⟩
  · rwa [Matrix.det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, one_mul]
  · obtain ⟨j, rfl⟩ := q.surjective j
    rw [← q1, submatrix_apply, q.symm_apply_apply, q.symm_apply_apply]
    rcases j with j | j <;> simp [Matrix.one_apply, eq_comm]
  · have h : (fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ_[p]) 0 Y Q).map (σ e • ·) = fromBlocks 1 0 Y Q := by
      rw [fromBlocks_map, ho, hz, (hfix e he).1, (hfix e he).2]
    exact congrFun (congrFun h (q.symm i)) (q.symm j)
  · beta_reduce
    rw [submatrix_apply]
    rcases q.symm i with i | i <;> rcases q.symm j with j | j
    · change ‖T e (Sum.inl i) (Sum.inl j)‖ ≤ 1
      rw [hT]; exact hint e i j
    · simp
    · simp
    · exact hB' e i j
  · obtain ⟨l, rfl⟩ := q.surjective l
    obtain ⟨j, rfl⟩ := q.surjective j
    beta_reduce
    rw [submatrix_apply, q.symm_apply_apply, q.symm_apply_apply]
    rcases l with l | l <;> rcases j with j | j
    · exact absurd ⟨j, rfl⟩ (h.1 ⟨l, rfl⟩)
    · rfl
    · rfl
    · exact absurd (h.2 j.2) l.2
  · have h2 : N1 e = (T e).submatrix q.symm q.symm := by rw [hT]; simp
    rw [h2, ← submatrix_map, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    congr 1
    conv_lhs => rw [hb e]
    rw [fromBlocks_map, fromBlocks_multiply, fromBlocks_multiply, ho, hz, (hrel e).1]
    simp [(hrel e).2]

end
end AbsoluteGrothendieck.LevelTower.Sc
