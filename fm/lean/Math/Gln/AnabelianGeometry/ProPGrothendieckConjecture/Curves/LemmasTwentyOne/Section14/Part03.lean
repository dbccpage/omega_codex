import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section14.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter

theorem subfield_isAlgebraic_trans {K : Type} [Field K] {A B : Subfield K} (h : ∀ x ∈ B, IsAlgebraic A x) {k : K}
    (hk : IsAlgebraic B k) : IsAlgebraic A k := by
  let C := algebraicClosure A K
  have hBC : B ≤ C.toSubfield := fun x hx => mem_algebraicClosure_iff.2 (h x hx)
  have h1 : IsAlgebraic C k :=
    IsAlgebraic.ringHom_of_comp_eq (S := C) (Subfield.inclusion hBC) (RingHom.id K) hk (RingHom.injective _) rfl
  exact h1.restrictScalars A

theorem subfield_isAlgebraic_mono {K : Type} [Field K] {A B : Subfield K} (h : B ≤ A) {k : K}
    (hk : IsAlgebraic B k) : IsAlgebraic A k :=
  subfield_isAlgebraic_trans (fun x hx => isAlgebraic_algebraMap (⟨x, h hx⟩ : A)) hk

theorem pow_sub_pow_ne_zero_of_transcendental {K : Type} [Field K] {k : K} (hk : Transcendental (⊥ : Subfield K) k) {a b : ℕ} (h : a ≠ b) :
    k ^ a - k ^ b ≠ 0 := by
  intro h0
  apply hk
  refine ⟨Polynomial.X ^ a - Polynomial.X ^ b, ?_, by simpa using h0⟩
  intro e
  have := congrArg (fun P => Polynomial.coeff P a) e
  simp [Polynomial.coeff_X_pow, h] at this

variable {K : Type} [NontriviallyNormedField K]

abbrev subfieldNontriviallyNormedField₄ (S : Subfield K) {l : K} (hl : l ∈ S) (h0 : l ≠ 0) (h1 : ‖l‖ < 1) : NontriviallyNormedField S :=
  { (inferInstance : NormedField S) with
    non_trivial := ⟨⟨l⁻¹, S.inv_mem hl⟩, by
      change 1 < ‖l⁻¹‖
      rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 h1⟩ }

theorem exists_lt_norm_sub_lt_of_properSpace (E : Subfield K) [ProperSpace E] (u : ℕ → K) (hu : ∀ n, u n ∈ E) (h1 : ∀ n, ‖u n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ i j, i < j ∧ ‖u i - u j‖ < ε := by
  obtain ⟨a, -, φ, hφ, ht⟩ := (isCompact_closedBall (0 : E) 1).tendsto_subseq (x := fun n => ⟨u n, hu n⟩)
    (fun n => mem_closedBall_zero_iff.2 (h1 n))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ht.cauchySeq ε hε
  refine ⟨φ N, φ (N + 1), hφ (Nat.lt_succ_self _), ?_⟩
  rw [← dist_eq_norm]
  exact hN N le_rfl (N + 1) (Nat.le_succ _)

theorem exists_properSpace_subfield_of_isAlgebraic (E0 : Subfield K) [LocallyCompactSpace E0] {l : K} (hl : l ∈ E0) (h0 : l ≠ 0) (h1 : ‖l‖ < 1) {μ : K}
    (hμ : IsAlgebraic E0 μ) : ∃ E : Subfield K, E0 ≤ E ∧ μ ∈ E ∧ ProperSpace E := by
  let _ := subfieldNontriviallyNormedField₄ E0 hl h0 h1
  let E := IntermediateField.adjoin E0 {μ}
  have : FiniteDimensional E0 E := IntermediateField.adjoin.finiteDimensional hμ.isIntegral
  let _ : NormedSpace E0 E := ⟨fun a x => norm_mul_le (a : K) (x : K)⟩
  have hp : ProperSpace E := FiniteDimensional.proper E0 E
  exact ⟨E.toSubfield, fun x hx => E.algebraMap_mem ⟨x, hx⟩, IntermediateField.mem_adjoin_simple_self _ _, hp⟩

theorem isAlgebraic_topologicalClosure_of_properSpace [CompleteSpace K] (E : Subfield K) [hp : ProperSpace E] {π : K} (hl : π ∈ E) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) :
    ∀ x ∈ E, IsAlgebraic (Subfield.closure {π}).topologicalClosure x := by
  intro x hx
  set G := (Subfield.closure {π}).topologicalClosure
  have hc : IsClosed (E : Set K) := (completeSpace_coe_iff_isComplete.1 (inferInstanceAs (CompleteSpace E))).isClosed
  have hG : G ≤ E := Subfield.topologicalClosure_minimal _ (Subfield.closure_le.2 (by simpa using hl)) hc
  have hπ : π ∈ G := Subfield.le_topologicalClosure _ (Subfield.subset_closure rfl)
  let _ := subfieldNontriviallyNormedField₄ G hπ h0 h1
  have : CompleteSpace G := (Subfield.isClosed_topologicalClosure _).completeSpace_coe
  let W : IntermediateField G K := E.toIntermediateField fun y => hG y.2
  have : ProperSpace W := hp
  let _ : NormedSpace G W := ⟨fun a x => norm_mul_le (a : K) (x : K)⟩
  have : FiniteDimensional G W := FiniteDimensional.of_locallyCompactSpace G
  exact (IntermediateField.isAlgebraic_iff (S := W) (x := ⟨x, hx⟩)).1 (Algebra.IsAlgebraic.isAlgebraic _)

variable [IsUltrametricDist K]

theorem exists_rat_norm_eq_rpow_neg (p : ℕ) (hp : p.Prime) (E : Subfield K) [ProperSpace E] {l π : K} (hl : l ∈ E) (h0 : l ≠ 0) (h1 : ‖l‖ < 1)
    {β : ℚ} (hβ : ‖l‖ = (p : ℝ) ^ (β : ℝ)) (hπ : π ∈ E) (hπ0 : π ≠ 0) : ∃ α : ℚ, ‖π‖ = (p : ℝ) ^ (-α : ℝ) := by
  have hl0 : 0 < ‖l‖ := norm_pos_iff.2 h0
  have hq : 0 < ‖π‖ := norm_pos_iff.2 hπ0
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hb : ∀ n : ℕ, ∃ b : ℤ, ‖l‖ < ‖π ^ n * l ^ b‖ ∧ ‖π ^ n * l ^ b‖ ≤ 1 := by
    intro n
    obtain ⟨b, hb1, hb2⟩ := exists_mem_Ioc_zpow (pow_pos hq n) ((one_lt_inv₀ hl0).2 h1)
    rw [inv_zpow] at hb1 hb2
    have hz : 0 < ‖l‖ ^ b := zpow_pos hl0 b
    refine ⟨b + 1, ?_, ?_⟩
    · rw [norm_mul, norm_pow, norm_zpow, zpow_add_one₀ hl0.ne', ← mul_assoc]
      rw [inv_lt_iff_one_lt_mul₀ hz] at hb1
      nlinarith
    · rw [norm_mul, norm_pow, norm_zpow]
      rwa [← one_div, le_div_iff₀ (zpow_pos hl0 _)] at hb2
  choose b hb1 hb2 using hb
  obtain ⟨i, j, hij, h⟩ := exists_lt_norm_sub_lt_of_properSpace E (fun n => π ^ n * l ^ b n) (fun n => mul_mem (pow_mem hπ _) (zpow_mem hl _)) hb2 hl0
  have e : ‖π ^ i * l ^ b i‖ = ‖π ^ j * l ^ b j‖ := by
    apply le_antisymm
    · simpa using ultrametric_norm_add_le_of_le (h.trans (hb1 j)).le le_rfl
    · simpa using ultrametric_norm_sub_le_of_le le_rfl (h.trans (hb1 i)).le
  simp only [norm_mul, norm_pow, norm_zpow] at e
  have e2 := congrArg Real.log e
  rw [Real.log_mul (pow_pos hq _).ne' (zpow_pos hl0 _).ne', Real.log_mul (pow_pos hq _).ne' (zpow_pos hl0 _).ne',
    Real.log_pow, Real.log_pow, Real.log_zpow, Real.log_zpow, hβ, Real.log_rpow hp0] at e2
  have hd : (j : ℝ) - i ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hij.ne')
  refine ⟨(b j - b i) * β / (j - i), ?_⟩
  apply Real.log_injOn_pos (Set.mem_Ioi.2 hq) (Set.mem_Ioi.2 (Real.rpow_pos_of_pos hp0 _))
  rw [Real.log_rpow hp0]
  push_cast
  field_simp
  linarith

theorem exists_artinSchreier_uniformizer_norm_eq_rpow [CompleteSpace K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (E0 : Subfield K) [LocallyCompactSpace E0] {l : K}
    (hl : l ∈ E0) (h0 : l ≠ 0) (h1 : ‖l‖ < 1) {β : ℚ} (hβ : ‖l‖ = (p : ℝ) ^ (β : ℝ)) {μ : K} (hμ : IsAlgebraic E0 μ)
    (ht : Transcendental (⊥ : Subfield K) μ) : ∃ (m : ℕ) (π : K) (α : ℚ), m ≠ 0 ∧ (μ ^ p ^ m - μ = π ∨ μ ^ p ^ m - μ = π⁻¹) ∧
      ‖π‖ < 1 ∧ ‖π‖ = (p : ℝ) ^ (-α : ℝ) ∧ ∀ k, IsAlgebraic E0 k → k ∈ V.AuxiliaryFieldSubset π := by
  obtain ⟨E, hE, hμE, _⟩ := exists_properSpace_subfield_of_isAlgebraic E0 hl h0 h1 hμ
  have hne : ∀ m ≠ 0, μ ^ p ^ m - μ ≠ 0 := fun m hm => by
    simpa using pow_sub_pow_ne_zero_of_transcendental ht (b := 1) (Nat.one_lt_pow hm hp.out.one_lt).ne'
  have hm : ∀ m, μ ^ p ^ m - μ ∈ E := fun m => sub_mem (pow_mem hμE _) hμE
  obtain ⟨m, π, hm0, hπ, hπ1, hπ0, hπE⟩ : ∃ (m : ℕ) (π : K), m ≠ 0 ∧ (μ ^ p ^ m - μ = π ∨ μ ^ p ^ m - μ = π⁻¹) ∧
      ‖π‖ < 1 ∧ π ≠ 0 ∧ π ∈ E := by
    by_cases h : ‖μ‖ ≤ 1
    · obtain ⟨i, j, hij, h⟩ := exists_lt_norm_sub_lt_of_properSpace E (fun n => μ ^ p ^ n) (fun n => pow_mem hμE _)
        (fun n => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h) one_pos
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
      have hd : d ≠ 0 := by omega
      refine ⟨d, _, hd, Or.inl rfl, ?_, hne d hd, hm d⟩
      have e : (μ ^ p ^ d - μ) ^ p ^ i = μ ^ p ^ (i + d) - μ ^ p ^ i := by
        rw [sub_pow_char_pow, ← pow_mul, ← pow_add, add_comm d i]
      rw [norm_sub_rev, ← e, norm_pow] at h
      exact lt_of_pow_lt_pow_left₀ (p ^ i) zero_le_one (by simpa using h)
    · push Not at h
      refine ⟨1, (μ ^ p ^ 1 - μ)⁻¹, one_ne_zero, Or.inr (inv_inv _).symm, ?_, inv_ne_zero (hne 1 one_ne_zero), inv_mem (hm 1)⟩
      rw [norm_inv]
      apply inv_lt_one_of_one_lt₀
      by_contra h2
      push Not at h2
      have h3 := ultrametric_norm_add_le_of_le (h2.trans h.le) (le_refl ‖μ‖)
      rw [sub_add_cancel, pow_one, norm_pow] at h3
      have := pow_lt_pow_right₀ h hp.out.one_lt
      rw [pow_one] at this
      linarith
  obtain ⟨α, hα⟩ := exists_rat_norm_eq_rpow_neg p hp.out E (hE hl) h0 h1 hβ hπE hπ0
  exact ⟨m, π, α, hm0, hπ, hπ1, hα, fun k hk => subfield_isAlgebraic_trans (isAlgebraic_topologicalClosure_of_properSpace E hπE hπ0 hπ1) (subfield_isAlgebraic_mono hE hk)⟩

theorem locallyCompactSpace_topologicalClosure_of_close_pairs [CompleteSpace K] (S : Subfield K)
    (h : ∀ ε > (0 : ℝ), ∀ u : ℕ → K, (∀ n, u n ∈ S ∧ ‖u n‖ < 1) → ∃ i j, i ≠ j ∧ ‖u i - u j‖ < ε) :
    LocallyCompactSpace S.topologicalClosure := by
  have tb : TotallyBounded (Metric.ball (0 : K) 1 ∩ S) := by
    rw [Metric.totallyBounded_iff]
    by_contra hn
    push Not at hn
    obtain ⟨ε, hε, hn⟩ := hn
    obtain ⟨f, hf, hf2⟩ := exists_seq_of_forall_finset_exists (fun x : K => x ∈ S ∧ ‖x‖ < 1) (fun x y => ε ≤ ‖x - y‖) (by
      intro s _
      obtain ⟨y, hy, hy2⟩ := Set.not_subset.1 (hn s s.finite_toSet)
      refine ⟨y, ⟨hy.2, mem_ball_zero_iff.1 hy.1⟩, fun x hx => ?_⟩
      by_contra h3
      exact hy2 (Set.mem_biUnion hx (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact not_le.1 h3)))
    obtain ⟨i, j, hij, h2⟩ := h ε hε f hf
    rcases lt_or_gt_of_ne hij with h3 | h3
    · exact absurd (hf2 i j h3) (not_le.2 h2)
    · exact absurd (hf2 j i h3) (not_le.2 (by rwa [norm_sub_rev]))
  have hc : IsCompact (closure (Metric.ball (0 : K) 1 ∩ S)) := tb.closure.isCompact_of_isClosed isClosed_closure
  have hc2 := (S.isClosed_topologicalClosure.isClosedEmbedding_subtypeVal).isCompact_preimage hc
  refine IsCompact.locallyCompactSpace_of_mem_nhds_of_addGroup (G := S.topologicalClosure) hc2 (x := 0) ?_
  refine mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun x hx => ?_
  exact Metric.isOpen_ball.inter_closure ⟨mem_ball_zero_iff.2 (mem_ball_zero_iff.1 hx), x.2⟩
end ProPGrothendieck.CurveTowers.U
