import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement

open Filter Complex
open scoped Classical ComplexConjugate ENNReal Topology InnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_par

variable {V H : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem low {ι : Type} {v : ι → H} (hv : Orthonormal ℂ v) (F y : H) (hy : y ∈ closure (Submodule.span ℂ (Set.range v) : Set H)) :
    ‖F‖ ^ 2 ≤ ∑' i, ‖⟪v i, F⟫_ℂ‖ ^ 2 + ‖F - y‖ ^ 2 := by
  refine closure_minimal (t := {y | ‖F‖ ^ 2 ≤ ∑' i, ‖⟪v i, F⟫_ℂ‖ ^ 2 + ‖F - y‖ ^ 2}) ?_ (isClosed_le continuous_const (by fun_prop)) hy
  intro y hy
  obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  show ‖F‖ ^ 2 ≤ ∑' i, ‖⟪v i, F⟫_ℂ‖ ^ 2 + ‖F - ∑ i ∈ l.support, l i • v i‖ ^ 2
  have h1 : ∑ i ∈ l.support, ‖⟪v i, F⟫_ℂ‖ ^ 2 ≤ ∑' i, ‖⟪v i, F⟫_ℂ‖ ^ 2 :=
    (hv.inner_products_summable F).sum_le_tsum _ fun _ _ => by positivity
  have h2 : ‖∑ i ∈ l.support, l i • v i‖ ^ 2 = ∑ i ∈ l.support, ‖l i‖ ^ 2 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, hv.inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul']; norm_cast
  have h3 : RCLike.re ⟪F, ∑ i ∈ l.support, l i • v i⟫_ℂ ≤ ∑ i ∈ l.support, ‖l i‖ * ‖⟪v i, F⟫_ℂ‖ := by
    rw [inner_sum, map_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_smul_right, norm_inner_symm, ← norm_mul]
    exact RCLike.re_le_norm _
  have h4 : 2 * ∑ i ∈ l.support, ‖l i‖ * ‖⟪v i, F⟫_ℂ‖ ≤ ∑ i ∈ l.support, ‖⟪v i, F⟫_ℂ‖ ^ 2 + ∑ i ∈ l.support, ‖l i‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (‖l i‖ - ‖⟪v i, F⟫_ℂ‖)]
  rw [@norm_sub_sq ℂ, h2]
  linarith

theorem cnt [TopologicalSpace.SeparableSpace H] {ι : Type} {v : ι → H} (hv : Orthonormal ℂ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (v i) (1 / 2)) (fun i j hij => ?_) (fun _ => Metric.isOpen_ball)
    fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  refine Metric.ball_disjoint_ball ?_
  rw [dist_eq_norm]
  have h : ‖v i - v j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, hv.1, hv.1, hv.2 hij]; norm_num
  nlinarith [norm_nonneg (v i - v j)]

def JointEigenvectors₂ (𝒯 : Set (Module.End ℂ V)) (A : Module.End ℂ V) : Set V := {x | (∀ T ∈ 𝒯, ∃ c : ℂ, T x = c • x) ∧ ∃ c : ℂ, c ≠ 0 ∧ A x = c • x}

theorem exists_maximal_orthonormal_joint_eigenvectors (j : V →ₗ[ℂ] H) (𝒯 : Set (Module.End ℂ V)) (A : Module.End ℂ V)
    (adj : ∀ T ∈ insert A 𝒯, ∀ y ∈ JointEigenvectors₂ 𝒯 A, ∃ d : ℂ, ∀ x, ⟪j y, j (T x)⟫_ℂ = d * ⟪j y, j x⟫_ℂ)
    (fd : ∀ c ≠ 0, FiniteDimensional ℂ (Module.End.eigenspace A c)) :
    ∃ s : Set H, s ⊆ j '' JointEigenvectors₂ 𝒯 A ∧ Orthonormal ℂ (Subtype.val : s → H) ∧ ∀ x ∈ JointEigenvectors₂ 𝒯 A, j x ∈ Submodule.span ℂ s := by
  obtain ⟨s, -, hs⟩ := zorn_subset_nonempty {s : Set H | s ⊆ j '' JointEigenvectors₂ 𝒯 A ∧ Orthonormal ℂ (Subtype.val : s → H)}
    (fun c hc cc _ => ⟨⋃₀ c, ⟨Set.sUnion_subset fun x xc => (hc xc).1, orthonormal_sUnion_of_directed cc.directedOn fun x xc => (hc xc).2⟩,
      fun _ => Set.subset_sUnion_of_mem⟩) ∅ ⟨Set.empty_subset _, orthonormal_empty ℂ H⟩
  obtain ⟨h1, h2⟩ := hs.1
  refine ⟨s, h1, h2, fun x hx => ?_⟩
  have hp : ∀ e : s, ∃ y ∈ JointEigenvectors₂ 𝒯 A, j y = e := fun e => h1 e.2
  choose p hpJ hpj using hp
  have key : ∀ T ∈ insert A 𝒯, ∀ c : ℂ, T x = c • x → ∀ e : s, ⟪e.1, j x⟫_ℂ ≠ 0 → T (p e) = c • p e := by
    intro T hT c hc e he
    obtain ⟨d, hd⟩ := adj T hT _ (hpJ e)
    obtain ⟨c', hc'⟩ : ∃ c' : ℂ, T (p e) = c' • p e := by
      rcases hT with rfl | hT
      · obtain ⟨c', -, h⟩ := (hpJ e).2; exact ⟨c', h⟩
      · exact (hpJ e).1 T hT
    have e1 := hd x
    have e2 := hd (p e)
    rw [hc, map_smul, inner_smul_right, hpj] at e1
    rw [hc', map_smul, inner_smul_right, hpj, inner_self_eq_norm_sq_to_K, h2.1 e] at e2
    rw [hc', mul_right_cancel₀ he e1]
    congr 1; simpa using e2
  obtain ⟨c, hc0, hc⟩ := hx.2
  have fin : {e : s | ⟪e.1, j x⟫_ℂ ≠ 0}.Finite := by
    haveI := fd c hc0
    have li : LinearIndependent ℂ fun e : {e : s | ⟪e.1, j x⟫_ℂ ≠ 0} =>
        (⟨p e.1, Module.End.mem_eigenspace_iff.2 (key A (Set.mem_insert _ _) c hc e.1 e.2)⟩ : Module.End.eigenspace A c) := by
      refine LinearIndependent.of_comp (j.comp (Module.End.eigenspace A c).subtype) ?_
      have := h2.linearIndependent.comp (Subtype.val : {e : s | ⟪e.1, j x⟫_ℂ ≠ 0} → s) Subtype.val_injective
      have e1 : (Subtype.val ∘ Subtype.val : {e : s | ⟪e.1, j x⟫_ℂ ≠ 0} → H) = fun e => j (p e.1) := funext fun e => (hpj e.1).symm
      rw [e1] at this
      exact this
    exact li.finite_of_isNoetherian
  set x' := x - ∑ e ∈ fin.toFinset, ⟪e.1, j x⟫_ℂ • p e with hx'
  have jx : j x' = j x - ∑ e ∈ fin.toFinset, ⟪e.1, j x⟫_ℂ • e.1 := by simp [hx', map_sum, hpj]
  have ev : ∀ T ∈ insert A 𝒯, ∀ c : ℂ, T x = c • x → T x' = c • x' := fun T hT c hc => by
    rw [hx', map_sub, map_sum, smul_sub, Finset.smul_sum, hc]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [map_smul, key T hT c hc e (by simpa using he), smul_comm]
  have ort : ∀ e : s, ⟪e.1, j x'⟫_ℂ = 0 := fun e => by
    rw [jx, inner_sub_right]
    by_cases he : e ∈ fin.toFinset
    · rw [h2.inner_right_sum _ he, sub_self]
    · have h0 : ⟪e.1, j x⟫_ℂ = 0 := by simpa using he
      rw [h0, inner_sum, Finset.sum_eq_zero, sub_self]
      intro e' he'
      rw [inner_smul_right, h2.2 (show e ≠ e' from fun h => he (h ▸ he')), mul_zero]
  have z : j x' = 0 := by
    by_contra hz
    have hn : ‖j x'‖ ≠ 0 := norm_ne_zero_iff.2 hz
    set u := ((‖j x'‖⁻¹ : ℝ) : ℂ) • x' with hu
    have uJ : u ∈ JointEigenvectors₂ 𝒯 A := ⟨fun T hT => by
      obtain ⟨c, hc⟩ := hx.1 T hT
      exact ⟨c, by rw [hu, map_smul, ev T (Set.mem_insert_of_mem _ hT) c hc, smul_comm]⟩,
      c, hc0, by rw [hu, map_smul, ev A (Set.mem_insert _ _) c hc, smul_comm]⟩
    have un : ‖j u‖ = 1 := by rw [hu, map_smul, norm_smul]; simp [hn]
    have uo : ∀ e ∈ s, ⟪e, j u⟫_ℂ = 0 := fun e he => by rw [hu, map_smul, inner_smul_right, ort ⟨e, he⟩, mul_zero]
    have us : j u ∉ s := fun h => by
      have := uo _ h
      rw [inner_self_eq_zero] at this
      rw [this, norm_zero] at un; exact zero_ne_one un
    have hon : Orthonormal ℂ (Subtype.val : ↥(insert (j u) s) → H) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨a, rfl | ha⟩
        · exact un
        · exact h2.1 ⟨a, ha⟩
      · rintro ⟨a, rfl | ha⟩ ⟨b, rfl | hb⟩ hab
        · exact absurd rfl hab
        · exact inner_eq_zero_symm.1 (uo b hb)
        · exact uo a ha
        · exact h2.2 (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) fun h => hab (Subtype.ext (congrArg (fun z : s => z.1) h))
    exact us (hs.2 ⟨Set.insert_subset ⟨u, uJ, rfl⟩ h1, hon⟩ (Set.subset_insert _ _) (Set.mem_insert _ _))
  rw [jx, sub_eq_zero] at z
  rw [z]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span e.2)

theorem exists_seq_joint_eigenvectors_bessel [TopologicalSpace.SeparableSpace H] (j : V →ₗ[ℂ] H) (𝒯 : Set (Module.End ℂ V)) (A : Module.End ℂ V)
    (adj : ∀ T ∈ insert A 𝒯, ∀ y ∈ JointEigenvectors₂ 𝒯 A, ∃ d : ℂ, ∀ x, ⟪j y, j (T x)⟫_ℂ = d * ⟪j y, j x⟫_ℂ)
    (fd : ∀ c ≠ 0, FiniteDimensional ℂ (Module.End.eigenspace A c)) :
    ∃ e : ℕ → V, (∀ i, e i = 0 ∨ (e i ≠ 0 ∧ e i ∈ JointEigenvectors₂ 𝒯 A)) ∧ ∀ F : H, ∑' i, ‖⟪j (e i), F⟫_ℂ‖ₑ ^ 2 ≤ ENNReal.ofReal (‖F‖ ^ 2) ∧
      ∀ y ∈ closure (j '' (Submodule.span ℂ (JointEigenvectors₂ 𝒯 A) : Set V)), ENNReal.ofReal (‖F‖ ^ 2 - ‖F - y‖ ^ 2) ≤ ∑' i, ‖⟪j (e i), F⟫_ℂ‖ₑ ^ 2 := by
  obtain ⟨s, h1, h2, h3⟩ := exists_maximal_orthonormal_joint_eigenvectors j 𝒯 A adj fd
  have hp : ∀ e : s, ∃ y ∈ JointEigenvectors₂ 𝒯 A, j y = e := fun e => h1 e.2
  choose p hpJ hpj using hp
  haveI := cnt h2
  obtain ⟨ι, hι⟩ := exists_injective_nat s
  refine ⟨Function.extend ι p 0, fun i => ?_, fun F => ?_⟩
  · by_cases hi : ∃ a, ι a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [hι.extend_apply]
      refine Or.inr ⟨fun h => ?_, hpJ a⟩
      have := h2.1 a
      rw [← hpj, h] at this; simp at this
    · left; rw [Function.extend_apply' _ _ _ hi]; rfl
  have e1 : ∑' i, ‖⟪j (Function.extend ι p 0 i), F⟫_ℂ‖ₑ ^ 2 = ENNReal.ofReal (∑' a : s, ‖⟪a.1, F⟫_ℂ‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (h2.inner_products_summable F), ← hι.tsum_eq]
    · refine tsum_congr fun a => ?_
      rw [hι.extend_apply, hpj, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    · intro i hi
      by_contra h
      apply hi
      beta_reduce
      rw [Function.extend_apply' _ _ _ h]; simp
  rw [e1]
  refine ⟨ENNReal.ofReal_le_ofReal (h2.tsum_inner_products_le F), fun y hy => ENNReal.ofReal_le_ofReal ?_⟩
  have := low h2 F y (closure_mono ?_ hy)
  · linarith
  · rintro _ ⟨x, hx, rfl⟩
    rw [Subtype.range_val]
    exact (Submodule.span_le (p := (Submodule.span ℂ s).comap j)).2 (fun x hx => h3 x hx) hx

end GeneralLinearForms.Proofs₂.PoincareParseval_par
