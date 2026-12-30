import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.SystemTranslation
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V]
variable {W : Subgroup F} [W.Normal] {k k' : ℕ} {c : Fin k → F} {y : Fin k' → W}
  {η : procyclicCosetSpace y ≃ₜ procyclicCosetSpace c}

theorem coeff_smul_mul_eq_coeff_smul_mul (hWo : IsOpen (W : Set F)) {o t : procyclicCosetSpace c → V} (hT : isProfiniteTreeModP p c V o t)
    (hη : ∀ (w : W) e, η (w • e) = (w : F) • η e) (U : Fin k' → ℤ_[p]ˣ)
    (hrel : ∀ H, IsEquivariantVertexHomSystem p W H → ∑ j, (U j : ℤ_[p]) * systemJump p W c o t H (η (baseEdge y j)) = 0)
    (huniq : ∀ z : Fin k' → ℤ_[p], (∀ H, IsEquivariantVertexHomSystem p W H →
      ∑ j, z j * systemJump p W c o t H (η (baseEdge y j)) = 0) → ∀ j j', z j * U j' = z j' * U j)
    (σ : F) (e e' : procyclicCosetSpace c) :
    (U (η.symm (σ • e)).1 : ℤ_[p]) * U (η.symm e').1 = U (η.symm (σ • e')).1 * U (η.symm e).1 := by
  classical
  let jE : procyclicCosetSpace c → Fin k' := fun e => (η.symm e).1
  let π : Fin k' → Fin k' := fun j => jE (σ • η (baseEdge y j))
  have hJE : ∀ H, IsEquivariantVertexHomSystem p W H → ∀ e, systemJump p W c o t H e = systemJump p W c o t H (η (baseEdge y (jE e))) := by
    intro H hH e
    obtain ⟨w, hw⟩ := exists_smul_baseEdge_eq₂ hη e
    conv_lhs => rw [← hw]
    exact J_W p hWo hT hH w _
  have hσe : ∀ e, jE (σ • e) = π (jE e) := by
    intro e
    obtain ⟨w, hw⟩ := exists_smul_baseEdge_eq₂ hη e
    have hj : jE e = (η.symm e).1 := rfl
    generalize (η.symm e).1 = j0 at hw hj
    rw [hj]
    subst hw
    have hm : σ * w * σ⁻¹ ∈ W := ‹W.Normal›.conj_mem _ w.2 σ
    have e1 : σ • (w : F) • η (baseEdge y j0) = ((⟨σ * w * σ⁻¹, hm⟩ : W) : F) • σ • η (baseEdge y j0) := by
      show _ = (σ * w * σ⁻¹) • σ • _
      rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]
    show jE (σ • (w : F) • η (baseEdge y j0)) = jE (σ • η (baseEdge y j0))
    rw [e1]
    exact symm_smul_fst_eq hη _ _
  have hinj : ∀ j j', π j = π j' → j = j' := by
    intro j j' h
    obtain ⟨w1, hw1⟩ := exists_smul_baseEdge_eq₂ hη (σ • η (baseEdge y j))
    obtain ⟨w2, hw2⟩ := exists_smul_baseEdge_eq₂ hη (σ • η (baseEdge y j'))
    change (w1 : F) • η (baseEdge y (π j)) = _ at hw1
    change (w2 : F) • η (baseEdge y (π j')) = _ at hw2
    rw [h] at hw1
    have hm : σ⁻¹ * ((w1 : F) * (w2 : F)⁻¹) * σ ∈ W := by
      have := ‹W.Normal›.conj_mem _ (W.mul_mem w1.2 (W.inv_mem w2.2)) σ⁻¹
      simpa using this
    have e1 : η (baseEdge y j) = ((⟨σ⁻¹ * ((w1 : F) * (w2 : F)⁻¹) * σ, hm⟩ : W) : F) • η (baseEdge y j') := by
      have a1 : η (baseEdge y j) = σ⁻¹ • (w1 : F) • η (baseEdge y (π j')) := by rw [hw1, inv_smul_smul]
      have a2 : η (baseEdge y (π j')) = (w2 : F)⁻¹ • σ • η (baseEdge y j') := by rw [← hw2, inv_smul_smul]
      rw [a1, a2]
      show _ = (σ⁻¹ * ((w1 : F) * (w2 : F)⁻¹) * σ) • _
      simp only [mul_smul]
    have := symm_smul_fst_eq hη ⟨σ⁻¹ * ((w1 : F) * (w2 : F)⁻¹) * σ, hm⟩ (η (baseEdge y j'))
    rw [← e1, symm_apply_baseEdge_fst, symm_apply_baseEdge_fst] at this
    exact this
  let z : Fin k' → ℤ_[p] := fun i => ∑ j ∈ Finset.univ.filter (fun j => π j = i), (U j : ℤ_[p])
  have hz : ∀ j, z (π j) = U j := by
    intro j
    show ∑ j' ∈ Finset.univ.filter (fun j' => π j' = π j), (U j' : ℤ_[p]) = U j
    rw [Finset.sum_filter, Finset.sum_eq_single j (fun b _ hb => by rw [if_neg (fun h => hb (hinj _ _ h))])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  have hzrel : ∀ H, IsEquivariantVertexHomSystem p W H → ∑ i, z i * systemJump p W c o t H (η (baseEdge y i)) = 0 := by
    intro H hH
    have e := hrel _ (sys_move p hH σ)
    simp only [systemJump_translate p hT] at e
    rw [← e]
    simp only [z, Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ π (fun j => (U j : ℤ_[p]) * systemJump p W c o t H (σ • η (baseEdge y j)))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    rw [hJE H hH (σ • η (baseEdge y j))]
    show _ = (U j : ℤ_[p]) * systemJump p W c o t H (η (baseEdge y (π j)))
    rw [hj.2]
  have hu := huniq z hzrel (π (jE e)) (π (jE e'))
  rw [hz, hz] at hu
  show (U (jE (σ • e)) : ℤ_[p]) * U (jE e') = U (jE (σ • e')) * U (jE e)
  rw [hσe, hσe]
  linear_combination -hu
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
