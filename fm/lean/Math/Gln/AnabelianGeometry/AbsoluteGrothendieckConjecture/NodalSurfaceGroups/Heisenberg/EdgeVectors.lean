import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Heisenberg.VertexCochains

namespace AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] {k : ℕ}

def ed : GraphFlag k 0 → Fin k := Sum.elim Prod.fst Fin.elim0

theorem sum_flags_eq_sum_edges {A : Type} [AddCommMonoid A] (f : GraphFlag k 0 → A) :
    ∑ b, f b = ∑ e : Fin k, (f (Sum.inl (e, false)) + f (Sum.inl (e, true))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [add_comm]

theorem jump_or_exists_multiplier_field {K : Type} [Field K] (G : CuspidalGraphOfGroups F k 0) (Λ : GraphFlag k 0 → K) (δ : Fin k → K) :
    (∃ ξ : GraphFlag k 0 → K, (∀ e : Fin k, ξ (Sum.inl (e, false)) + ξ (Sum.inl (e, true)) = δ e) ∧
      ∀ v : Fin (G.r + 1), ∑ b : {b : GraphFlag k 0 // G.vx b = v}, Λ b.1 * ξ b.1 = 0) ∨
    ∃ (μ : Fin k → K) (m : Fin (G.r + 1) → K), ∑ e, μ e * δ e ≠ 0 ∧
      ∀ b : GraphFlag k 0, Λ b * m (G.vx b) = μ (ed b) := by
  classical
  let w : GraphFlag k 0 → (Fin k → K) × (Fin (G.r + 1) → K) := fun b => (Pi.single (ed b) 1, Pi.single (G.vx b) (Λ b))
  by_cases h : ((δ, 0) : (Fin k → K) × (Fin (G.r + 1) → K)) ∈ Submodule.span K (Set.range w)
  · obtain ⟨ξ, hξ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h
    refine Or.inl ⟨ξ, fun e => ?_, fun v => ?_⟩
    · have h3 := congrFun (congrArg Prod.fst hξ) e
      rw [Prod.fst_sum, Finset.sum_apply, sum_flags_eq_sum_edges] at h3
      simpa [w, ed, Pi.single_apply, Finset.sum_add_distrib] using h3
    · have h3 := congrFun (congrArg Prod.snd hξ) v
      rw [Prod.snd_sum, Finset.sum_apply] at h3
      rw [← Finset.sum_subtype (Finset.univ.filter fun b => G.vx b = v) (by simp) fun b => Λ b * ξ b,
        Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h3
      simp [w, Pi.single_apply, eq_comm, mul_comm]
  · obtain ⟨f, hf, hb⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    refine Or.inr ⟨fun e => f (Pi.single e 1, 0), fun v => -f (0, Pi.single v 1), fun h0 => hf ?_, fun b => ?_⟩
    · have : ((δ, 0) : (Fin k → K) × (Fin (G.r + 1) → K)) = ∑ e, δ e • (Pi.single e 1, 0) := by
        ext i
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      rw [this, map_sum, ← h0]
      exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul, mul_comm]
    · have h3 : f (w b) = 0 := by
        rw [← Submodule.mem_bot K, ← hb]
        exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨b, rfl⟩)
      have : w b = (Pi.single (ed b) 1, 0) + Λ b • (0, Pi.single (G.vx b) 1) := by
        ext i
        · simp [w]
        · simp [w, Pi.single_apply]
      rw [this, map_add, map_smul, smul_eq_mul] at h3
      linear_combination -h3

theorem jump_or_exists_multiplier_padic (G : CuspidalGraphOfGroups F k 0) (Λ : GraphFlag k 0 → ℤ_[p]) (δ : Fin k → ℤ_[p]) :
    (∃ (κ : ℤ_[p]) (ξ : GraphFlag k 0 → ℤ_[p]), κ ≠ 0 ∧
      (∀ e : Fin k, ξ (Sum.inl (e, false)) + ξ (Sum.inl (e, true)) = κ * δ e) ∧
      ∀ v : Fin (G.r + 1), ∑ b : {b : GraphFlag k 0 // G.vx b = v}, Λ b.1 * ξ b.1 = 0) ∨
    ∃ (μ : Fin k → ℚ_[p]) (m : Fin (G.r + 1) → ℚ_[p]), ∑ e, μ e * (δ e : ℚ_[p]) ≠ 0 ∧
      ∀ b : GraphFlag k 0, (Λ b : ℚ_[p]) * m (G.vx b) = μ (ed b) := by
  refine (jump_or_exists_multiplier_field G (fun b => (Λ b : ℚ_[p])) fun e => (δ e : ℚ_[p])).imp_left ?_
  rintro ⟨w, h1, h2⟩
  let ι : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
  have hι : Function.Injective ι := IsFractionRing.injective ℤ_[p] ℚ_[p]
  obtain ⟨⟨c, hc⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) w
  choose ξ hξ using hint
  have hξ' : ∀ i, ι (ξ i) = ι c * w i := fun i => by
    rw [← Algebra.smul_def]; exact hξ i
  refine ⟨c, ξ, nonZeroDivisors.ne_zero hc, fun e => hι ?_, fun v => hι ?_⟩
  · rw [map_add, hξ', hξ', ← mul_add, h1, map_mul]
    rfl
  · rw [map_sum, map_zero, ← mul_zero (ι c), ← h2 v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, hξ', mul_left_comm]
    rfl

end
end AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
