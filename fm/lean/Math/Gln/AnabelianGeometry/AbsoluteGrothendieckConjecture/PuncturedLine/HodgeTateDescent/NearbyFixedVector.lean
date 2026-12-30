import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.AveragingStep

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section
open Filter Topology

variable {𝕜 X K : Type} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [IsUltrametricDist X]
  [CompleteSpace X] [Group K] [TopologicalSpace K] (A : semilinearIsometricAction 𝕜 X K)

theorem exists_fixed_norm_sub_le_of_almost_fixed (I : Subgroup K) (hI : I.Normal) (hT : hasTraceOneAveragingElements A I) (P : Submodule 𝕜 X)
    (hP : IsClosed (P : Set X)) (hPa : ∀ σ, ∀ x ∈ P, A.a σ x ∈ P) (ψ : X) (hψ : ψ ∈ P)
    (hψI : ∀ i ∈ I, A.a i ψ = ψ) (η : ℝ) (hη : 0 < η) (hψη : ∀ σ, ‖A.a σ ψ - ψ‖ ≤ η) :
    ∃ φ ∈ P, (∀ σ, A.a σ φ = φ) ∧ ‖φ - ψ‖ ≤ η := by
  have key : ∀ (n : ℕ) (φ : X), φ ∈ P → (∀ i ∈ I, A.a i φ = φ) → (∀ σ, ‖A.a σ φ - φ‖ ≤ η / 2 ^ n) →
      ∃ φ1 ∈ P, (∀ i ∈ I, A.a i φ1 = φ1) ∧ ‖φ1 - φ‖ ≤ η / 2 ^ n ∧
        ∀ σ, ‖A.a σ φ1 - φ1‖ ≤ η / 2 ^ (n + 1) := fun n φ h1 h2 h3 => by
    obtain ⟨φ1, a1, a2, a3, a4⟩ := exists_near_vector_displacement_le_half A I hI hT P hPa φ h1 h2 (η / 2 ^ n) (by positivity) h3
    exact ⟨φ1, a1, a2, a3, fun σ => (a4 σ).trans_eq (by rw [pow_succ, div_div])⟩
  classical
  let T : ℕ → X → X := fun n φ =>
    if h : φ ∈ P ∧ (∀ i ∈ I, A.a i φ = φ) ∧ (∀ σ, ‖A.a σ φ - φ‖ ≤ η / 2 ^ n) then
      (key n φ h.1 h.2.1 h.2.2).choose else φ
  let u : ℕ → X := fun n => Nat.rec ψ (fun n φ => T n φ) n
  have hu : ∀ n, (u n ∈ P ∧ (∀ i ∈ I, A.a i (u n) = u n) ∧ (∀ σ, ‖A.a σ (u n) - u n‖ ≤ η / 2 ^ n)) ∧
      ‖u (n + 1) - u n‖ ≤ η / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      have h0 : u 0 ∈ P ∧ (∀ i ∈ I, A.a i (u 0) = u 0) ∧ (∀ σ, ‖A.a σ (u 0) - u 0‖ ≤ η / 2 ^ 0) :=
        ⟨hψ, hψI, fun σ => by simpa [u] using hψη σ⟩
      refine ⟨h0, ?_⟩
      show ‖T 0 (u 0) - u 0‖ ≤ _
      simp only [T, dif_pos h0]
      exact (key 0 (u 0) h0.1 h0.2.1 h0.2.2).choose_spec.2.2.1
    | succ n ih =>
      obtain ⟨h0, -⟩ := ih
      have e : u (n + 1) = T n (u n) := rfl
      have s := (key n (u n) h0.1 h0.2.1 h0.2.2).choose_spec
      have h1 : u (n + 1) ∈ P ∧ (∀ i ∈ I, A.a i (u (n + 1)) = u (n + 1)) ∧
          (∀ σ, ‖A.a σ (u (n + 1)) - u (n + 1)‖ ≤ η / 2 ^ (n + 1)) := by
        rw [e]; simp only [T, dif_pos h0]; exact ⟨s.1, s.2.1, s.2.2.2⟩
      refine ⟨h1, ?_⟩
      have e' : u (n + 1 + 1) = T (n + 1) (u (n + 1)) := rfl
      rw [e']
      simp only [T, dif_pos h1]
      exact (key (n + 1) (u (n + 1)) h1.1 h1.2.1 h1.2.2).choose_spec.2.2.1
  have hc : CauchySeq u := cauchySeq_of_le_geometric_two (C := 2 * η) fun n => by
    rw [dist_comm, dist_eq_norm]
    exact (hu n).2.trans_eq (by ring)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have hball : ∀ n, ‖u n - ψ‖ ≤ η := by
    intro n
    induction n with
    | zero => simp [u, hη.le]
    | succ n ih =>
      have e : u (n + 1) - ψ = (u (n + 1) - u n) + (u n - ψ) := by abel
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hu n).2.trans ?_) ih)
      exact div_le_self hη.le (one_le_pow₀ (by norm_num))
  refine ⟨L, hP.mem_of_tendsto hL (Eventually.of_forall fun n => (hu n).1.1), fun σ => ?_, ?_⟩
  · have h1 : Tendsto (fun n => A.a σ (u n)) atTop (𝓝 (A.a σ L)) :=
      ((isometry_semilinearIsometricAction A σ).continuous.tendsto L).comp hL
    have h2 : Tendsto (fun n => A.a σ (u n) - u n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hu n).1.2.2 σ) ?_
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul η
      simpa [div_eq_mul_inv] using this
    exact sub_eq_zero.mp (tendsto_nhds_unique (h1.sub hL) h2)
  · exact (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).mem_of_tendsto hL
      (Eventually.of_forall hball)

end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
