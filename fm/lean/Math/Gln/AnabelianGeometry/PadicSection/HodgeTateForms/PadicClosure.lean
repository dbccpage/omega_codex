import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open Polynomial UniformSpace

theorem exists_root_norm_le {K : Type} [NormedField K] [IsAlgClosed K] {P : K[X]} (hP : P.natDegree ≠ 0)
    (x : K) : ∃ y, P.IsRoot y ∧ ‖P.leadingCoeff‖ * ‖x - y‖ ^ P.natDegree ≤ ‖P.eval x‖ := by
  have hcard : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨y, hy, hmin⟩ := Multiset.exists_min_image (s := P.roots) (fun y => ‖x - y‖₊)
    (by rwa [Ne, ← Multiset.card_eq_zero, hcard])
  refine ⟨y, isRoot_of_mem_roots hy, ?_⟩
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul]
  gcongr
  change ‖x - y‖₊ ^ _ ≤ nnnormHom (P.roots.map (x - ·)).prod
  rw [map_multiset_prod, Multiset.map_map, ← hcard, ← Multiset.card_map (nnnormHom ∘ (x - ·))]
  exact Multiset.pow_card_le_prod (Multiset.forall_mem_map_iff.2 hmin)

variable {p : ℕ} [Fact p.Prime]

theorem norm_algEquiv_apply (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p) : ‖σ x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv σ x).symm

theorem isCompact_closure_range (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    [hL : FiniteDimensional ℚ_[p] L] {ι : Type} {a : ι → PadicAlgCl p} (ha : ∀ i, a i ∈ L) {M : ℝ}
    (hM : ∀ i, ‖a i‖ ≤ M) : IsCompact (closure (Set.range a)) := by
  let V : Submodule ℚ_[p] (PadicAlgCl p) := Subalgebra.toSubmodule L.toSubalgebra
  have : FiniteDimensional ℚ_[p] V := hL
  have := FiniteDimensional.proper ℚ_[p] V
  exact ((isCompact_closedBall (0 : V) M).image continuous_subtype_val).closure_of_subset
    (Set.range_subset_iff.2 fun i => ⟨⟨a i, ha i⟩, mem_closedBall_zero_iff.2 (hM i), rfl⟩)

theorem exists_norm_max_of_isCompact {ι : Type} [Nonempty ι] {a : ι → PadicAlgCl p}
    (h : IsCompact (closure (Set.range a))) : ∃ i, ∀ j, ‖a j‖ ≤ ‖a i‖ := by
  obtain ⟨x, hx, hmax⟩ := h.exists_isMaxOn (Set.range_nonempty a).closure continuous_norm.continuousOn
  suffices ∃ i, ‖x‖ ≤ ‖a i‖ from this.imp fun i hi j => le_trans (hmax (subset_closure ⟨j, rfl⟩)) hi
  rcases eq_or_ne x 0 with rfl | h₀
  · simp
  obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.1 hx ‖x‖ (norm_pos_iff.2 h₀)
  have := IsUltrametricDist.norm_add_le_max (x - a i) (a i)
  rw [sub_add_cancel, le_max_iff, ← dist_eq_norm] at this
  exact ⟨i, this.resolve_left hi.not_ge⟩

theorem exists_rootOfUnity_near {x : PadicAlgCl p} (hx : ‖x‖ ≤ 1) :
    ∃ ζ : PadicAlgCl p, ‖x - ζ‖ < 1 ∧ (ζ = 0 ∨ ∃ n ≠ 0, ζ ^ n = 1) := by
  rcases hx.lt_or_eq with hx | hx
  · exact ⟨0, by rwa [sub_zero], .inl rfl⟩
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  obtain ⟨y, -, φ, hφ, hy⟩ := (isCompact_closure_range (.adjoin ℚ_[p] {x}) (a := fun n : ℕ => x ^ n)
    (pow_mem (IntermediateField.mem_adjoin_simple_self _ x)) (M := 1) (by simp [hx])).tendsto_subseq
    (x := fun n : ℕ => x ^ n) fun n => subset_closure ⟨n, rfl⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hy.cauchySeq 1 one_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (hφ N.lt_add_one)
  have h : dist (x ^ φ (N + 1)) (x ^ φ N) < 1 := hN (N + 1) N.le_succ
  rw [dist_eq_norm, hn, add_assoc, pow_add, ← mul_sub_one, norm_mul, norm_pow, hx, one_pow, one_mul] at h
  obtain ⟨ζ, hζ, hle⟩ := exists_root_norm_le (P := X ^ (n + 1) - C 1)
    (by rw [natDegree_X_pow_sub_C]; omega) x
  rw [leadingCoeff_X_pow_sub_C n.succ_pos, natDegree_X_pow_sub_C, norm_one, one_mul] at hle
  exact ⟨ζ, (pow_lt_one_iff_of_nonneg (norm_nonneg _) n.succ_ne_zero).1 (hle.trans_lt (by simpa using h)),
    .inr ⟨n + 1, n.succ_ne_zero, by simpa [sub_eq_zero] using hζ⟩⟩

theorem exists_completionAction (p : ℕ) [Fact p.Prime] :
    ∃ α : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* (ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p]),
      ∀ σ, (∀ x : PadicAlgCl p, α σ x = σ x) ∧ ∀ x, ‖α σ x‖ = ‖x‖ := by
  have hc (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : Continuous σ :=
    (AddMonoidHomClass.isometry_of_norm σ (norm_algEquiv_apply σ)).continuous
  have (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
      ∃ τ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p], Continuous τ ∧ ∀ x : PadicAlgCl p, τ x = σ x := by
    let τ : ℂ_[p] ≃+* ℂ_[p] := Completion.mapRingEquiv σ.toRingEquiv (hc σ) (hc σ.symm)
    have h (x : PadicAlgCl p) : τ x = σ x :=
      Completion.mapRingHom_coe (f := σ.toRingEquiv.toRingHom) (hc σ) x
    exact ⟨.ofRingEquiv (f := τ) fun a => (h _).trans (congrArg _ (σ.commutes a)),
      Completion.continuous_map, h⟩
  choose α hα h using this
  refine ⟨.mk' α fun σ τ => DFunLike.coe_injective ?_, fun σ => ⟨h σ, fun x => ?_⟩⟩
  · exact Completion.ext (hα _) ((hα σ).comp (hα τ)) fun x => by simp only [AlgEquiv.mul_apply, h]
  · refine Completion.ext' (hα σ).norm continuous_norm (fun x => ?_) x
    rw [h, PadicComplex.norm_extends, PadicComplex.norm_extends, norm_algEquiv_apply]

end MainClauses.AnabelianReciprocity.PadicSection.Forms
