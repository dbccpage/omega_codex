import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02

namespace AbsoluteGrothendieck.PuncturedLineInertia.TsenTheorem₂
noncomputable section
variable {k M : Type} [Field k] [Field M] [Algebra k M]

def powersSpanDegreeLe (k : Type) [Field k] [Algebra k M] (T : M) (n : ℕ) : Submodule k M :=
  Submodule.span k {y : M | ∃ s : ℕ, s ≤ n ∧ T ^ s = y}

theorem powersSpanDegreeLe_mul_le (T : M) (a b : ℕ) : powersSpanDegreeLe k T a * powersSpanDegreeLe k T b ≤ powersSpanDegreeLe k T (a + b) := by
  unfold powersSpanDegreeLe
  rw [Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨s + t, by omega, pow_add _ _ _⟩

theorem powersSpanDegreeLe_pow_le (T : M) (a e : ℕ) : powersSpanDegreeLe k T a ^ e ≤ powersSpanDegreeLe k T (e * a) := by
  induction e with
  | zero => rw [pow_zero, Submodule.one_le]; exact Submodule.subset_span ⟨0, Nat.zero_le _, pow_zero _⟩
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_le_mul_left ih _).trans (powersSpanDegreeLe_mul_le T _ _)

theorem P_aeval (T : M) (n : ℕ) (q : Polynomial k) (hq : q.natDegree ≤ n) :
    Polynomial.aeval T q ∈ powersSpanDegreeLe k T n := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ?_, rfl⟩)
  have := Finset.mem_range.1 hs
  omega

theorem degreeFiltration_mul_span {μ : Type} (T : M) (n : ℕ) (b : μ → M) :
    powersSpanDegreeLe k T n * Submodule.span k (Set.range b) =
      Submodule.span k (Set.range fun q : Fin (n + 1) × μ => T ^ (q.1 : ℕ) * b q.2) := by
  unfold powersSpanDegreeLe
  rw [Submodule.span_mul_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
    exact ⟨(⟨s, by omega⟩, l), rfl⟩
  · rintro ⟨⟨s, l⟩, rfl⟩
    exact ⟨_, ⟨s, by omega, rfl⟩, _, ⟨l, rfl⟩, rfl⟩

theorem exists_finite_powersSpanDegreeLe_mul_le_finrank_le {μ : Type} [Fintype μ] (T : M) (n r : ℕ) (b : μ → M) (U : Submodule k M) (h : M) (hh : h ≠ 0)
    (hU : ∀ u ∈ U, h * u ∈ powersSpanDegreeLe k T r * Submodule.span k (Set.range b)) :
    ∃ W : Submodule k M, Module.Finite k W ∧ powersSpanDegreeLe k T n * U ≤ W ∧
      Module.finrank k W ≤ (n + r + 1) * Fintype.card μ := by
  refine ⟨Submodule.span k (Set.range fun q : Fin (n + r + 1) × μ => h⁻¹ * (T ^ (q.1 : ℕ) * b q.2)),
    Module.Finite.span_of_finite _ (Set.finite_range _), ?_, ?_⟩
  · refine Submodule.mul_le.2 fun y hy u hu => ?_
    have h1 : y * (h * u) ∈ powersSpanDegreeLe k T (n + r) * Submodule.span k (Set.range b) := by
      refine mul_le_mul_left (powersSpanDegreeLe_mul_le T n r) _ ?_
      rw [mul_assoc]
      exact Submodule.mul_mem_mul hy (hU u hu)
    rw [degreeFiltration_mul_span] at h1
    have h2 := Submodule.mem_map_of_mem (f := LinearMap.mulLeft k h⁻¹) h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    have h3 : LinearMap.mulLeft k h⁻¹ (y * (h * u)) = y * u := by
      rw [LinearMap.mulLeft_apply]; field_simp
    rw [h3] at h2
    exact h2
  · simpa [Set.finrank] using finrank_range_le_card (R := k)
      fun q : Fin (n + r + 1) × μ => h⁻¹ * (T ^ (q.1 : ℕ) * b q.2)

end
end AbsoluteGrothendieck.PuncturedLineInertia.TsenTheorem₂
