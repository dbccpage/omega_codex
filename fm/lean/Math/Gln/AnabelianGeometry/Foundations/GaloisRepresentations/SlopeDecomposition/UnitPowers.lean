import Mathlib
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.FunctionFieldLanglands.KrasnerApproximation
variable {p : ℕ} [Fact p.Prime]

theorem krasner_eventually_mem_adjoin (t : PadicAlgCl p) : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ y, ‖t - y‖ < δ → t ∈ ℚ_[p]⟮y⟯ := by
  have hi : IsIntegral ℚ_[p] t := Algebra.IsIntegral.isIntegral t
  have : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ r ∈ (minpoly ℚ_[p] t).rootSet (PadicAlgCl p), t ≠ r → δ < ‖t - r‖ := by
    rw [Filter.eventually_all_finite (rootSet_finite _ _)]
    intro r _
    by_cases h : t = r
    · simp [h]
    · exact Filter.Eventually.mono (nhdsWithin_le_nhds (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 h)))) fun δ a _ => a
  refine this.mono fun δ h y hy => IsKrasner.krasner (Algebra.IsSeparable.isSeparable _ t) (IsAlgClosed.splits _)
    (Algebra.IsIntegral.isIntegral y) fun x hx hne => hy.trans (h x ((isConjRoot_iff_mem_minpoly_rootSet hi).1 hx) hne)

theorem near (n : ℕ) (R B : ℝ) (hR : 1 ≤ R) : ∃ T : Set (PadicAlgCl p), T.Finite ∧ ∀ c ∈ Metric.closedBall (0 : Fin n → ℚ_[p]) B,
    ∀ y : PadicAlgCl p, ‖y‖ ≤ R → y ^ n + ∑ i, c i • y ^ (i : ℕ) = 0 → ∃ t ∈ T, t ∈ ℚ_[p]⟮y⟯ ∧ ‖t - y‖ < 1 := by
  refine (isCompact_closedBall (0 : Fin n → ℚ_[p]) B).induction_on (p := fun s => ∃ T : Set (PadicAlgCl p), T.Finite ∧ ∀ c ∈ s,
    ∀ y : PadicAlgCl p, ‖y‖ ≤ R → y ^ n + ∑ i, c i • y ^ (i : ℕ) = 0 → ∃ t ∈ T, t ∈ ℚ_[p]⟮y⟯ ∧ ‖t - y‖ < 1) ⟨∅, by simp, by simp⟩ ?_ ?_ ?_
  · rintro s t h ⟨T, a, b⟩; exact ⟨T, a, fun c hc => b c (h hc)⟩
  · rintro s t ⟨T, a, b⟩ ⟨T', a', b'⟩
    refine ⟨T ∪ T', a.union a', fun c hc y h1 h2 => ?_⟩
    rcases hc with hc | hc
    · obtain ⟨t, x, z⟩ := b c hc y h1 h2; exact ⟨t, Or.inl x, z⟩
    · obtain ⟨t, x, z⟩ := b' c hc y h1 h2; exact ⟨t, Or.inr x, z⟩
  · intro c0 _
    set f : (PadicAlgCl p)[X] := X ^ n + ∑ i : Fin n, C (algebraMap _ _ (c0 i)) * X ^ (i : ℕ) with hf
    have hlt : (∑ i : Fin n, C (algebraMap _ (PadicAlgCl p) (c0 i)) * X ^ (i : ℕ)).degree < (n : WithBot ℕ) := degree_sum_fin_lt _
    have hm : f.Monic := monic_X_pow_add hlt
    have hd : f.natDegree = n := by
      rw [hf, natDegree_add_eq_left_of_degree_lt (by simpa using hlt)]; simp
    have hc : f.roots.card = n := by rw [← hd]; exact IsAlgClosed.card_roots_eq_natDegree
    have h1 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ t ∈ f.roots.toFinset, ∀ y, ‖t - y‖ < δ → t ∈ ℚ_[p]⟮y⟯ :=
      (Filter.eventually_all_finset _).2 fun t _ => krasner_eventually_mem_adjoin t
    obtain ⟨δ, ⟨hδ, h0⟩, h2⟩ := ((h1.and self_mem_nhdsWithin).and (nhdsWithin_le_nhds (gt_mem_nhds one_pos))).exists
    have h0 : 0 < δ := h0
    refine ⟨Metric.ball c0 (δ ^ n / R ^ n), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity)),
      f.roots.toFinset, Finset.finite_toSet _, fun c hcb y hy hz => ?_⟩
    by_contra hno
    have h3 : ∀ t ∈ f.roots, δ ≤ ‖y - t‖ := fun t ht => by
      by_contra h
      rw [not_le, norm_sub_rev] at h
      exact hno ⟨t, by simpa using ht, hδ t (by simpa using ht) y h, h.trans h2⟩
    have h4 : δ ^ n ≤ ‖f.eval y‖ := by
      rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hm, ← hc]
      generalize f.roots = s at h3
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
        exact mul_le_mul (h3 a (by simp)) (ih fun t ht => h3 t (by simp [ht])) (by positivity) (norm_nonneg _)
    have h5 : f.eval y = ∑ i, (c0 i - c i) • y ^ (i : ℕ) := by
      simp only [hf, eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C, sub_smul, Finset.sum_sub_distrib, ← Algebra.smul_def]
      linear_combination hz
    rw [h5] at h4
    have h6 : ‖∑ i, (c0 i - c i) • y ^ (i : ℕ)‖ ≤ dist c c0 * R ^ n := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
      rw [norm_smul, norm_pow]
      refine mul_le_mul ?_ ((pow_le_pow_left₀ (norm_nonneg _) hy _).trans (pow_le_pow_right₀ hR i.2.le)) (by positivity) dist_nonneg
      rw [← dist_eq_norm, dist_comm]; exact dist_le_pi_dist c c0 i
    have := (lt_div_iff₀ (by positivity)).1 (Metric.mem_ball.1 hcb)
    linarith

theorem exists_finite_near_of_natDegree_minpoly_le (n : ℕ) (R : ℝ) (hR : 1 ≤ R) : ∃ T : Set (PadicAlgCl p), T.Finite ∧
    ∀ y : PadicAlgCl p, ‖y‖ ≤ R → (minpoly ℚ_[p] y).natDegree ≤ n → ∃ t ∈ T, t ∈ ℚ_[p]⟮y⟯ ∧ ‖t - y‖ < 1 := by
  choose T a b using fun k => near (p := p) k R (max R 1 ^ k * k.choose (k / 2)) hR
  refine ⟨⋃ k ∈ Set.Iic n, T k, (Set.finite_Iic n).biUnion fun k _ => a k, fun y hy hn => ?_⟩
  have hi : IsIntegral ℚ_[p] y := Algebra.IsIntegral.isIntegral y
  obtain ⟨t, h, h'⟩ := b _ (fun i : Fin (minpoly ℚ_[p] y).natDegree => (minpoly ℚ_[p] y).coeff i) (by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have := coeff_bdd_of_roots_le (B := R) (algebraMap _ (PadicAlgCl p)) (minpoly.monic hi) (IsAlgClosed.splits _) le_rfl (fun z hz => by
      have : IsConjRoot ℚ_[p] y z := (isConjRoot_iff_mem_minpoly_aroots hi).2 hz
      rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p]] at hy ⊢
      unfold spectralNorm at hy ⊢
      rwa [← this]) i
    simpa using this) y hy (by
    have := minpoly.aeval ℚ_[p] y
    rw [aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic hi).coeff_natDegree, one_smul, add_comm, Finset.sum_range] at this
    exact this)
  exact ⟨t, Set.mem_biUnion hn h, h'⟩

theorem fin (k : ℕ) : ∀ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E →
    ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧ ∀ M : IntermediateField ℚ_[p] (PadicAlgCl p),
      FiniteDimensional ℚ_[p] M → E ≤ M → Module.finrank ℚ_[p] M ≤ Module.finrank ℚ_[p] E + k → M ≤ L := by
  induction k with
  | zero => exact fun E h => ⟨E, h, fun M _ a b => (eq_of_le_of_finrank_le a b).ge⟩
  | succ k ih =>
    intro E hE
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℚ_[p]
    obtain ⟨T, hT, h⟩ := exists_finite_near_of_natDegree_minpoly_le (p := p) (Module.finrank ℚ_[p] E + (k + 1)) (‖c‖ + 1) (by linarith)
    have fd : ∀ u : PadicAlgCl p, FiniteDimensional ℚ_[p] ℚ_[p]⟮u⟯ := fun u => adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral u)
    choose L a b using fun t : T => ih (E ⊔ ℚ_[p]⟮t.1⟯) inferInstance
    have := hT.to_subtype
    refine ⟨E ⊔ ⨆ t, L t, inferInstance, fun M hM h1 h2 => ?_⟩
    by_cases h3 : M ≤ E
    · exact h3.trans le_sup_left
    have : FiniteDimensional ℚ_[p] M.toSubalgebra.toSubmodule := hM
    obtain ⟨y, h4, h5⟩ := riesz_lemma_of_norm_lt hc (lt_add_one _) (F := E.toSubalgebra.toSubmodule.comap M.toSubalgebra.toSubmodule.subtype)
      (Submodule.closed_of_finiteDimensional _) (by
        obtain ⟨x, h, h'⟩ := SetLike.not_le_iff_exists.1 h3
        exact ⟨⟨x, h⟩, h'⟩)
    have hy : ℚ_[p]⟮y.1⟯ ≤ M := adjoin_simple_le_iff.2 y.2
    obtain ⟨t, t1, t2, t3⟩ := h y.1 h4 (by
      rw [← adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
      exact (finrank_le_of_le_right hy).trans h2)
    have t4 : t ∉ E := fun ht => by
      have := h5 ⟨t, hy t2⟩ ht
      rw [norm_sub_rev] at t3
      exact absurd t3 (not_lt.2 this)
    refine (b ⟨t, t1⟩ M hM (sup_le h1 (adjoin_simple_le_iff.2 (hy t2))) ?_).trans ((le_iSup L _).trans le_sup_right)
    have : Module.finrank ℚ_[p] E < Module.finrank ℚ_[p] ↥(E ⊔ ℚ_[p]⟮t⟯) := by
      by_contra hh
      have := eq_of_le_of_finrank_le (le_sup_left : E ≤ E ⊔ ℚ_[p]⟮t⟯) (not_lt.1 hh)
      exact t4 (this ▸ le_sup_right (a := E) (mem_adjoin_simple_self _ t))
    dsimp only; omega

theorem bdd (n : ℕ) : ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧
    ∀ y, (minpoly ℚ_[p] y).natDegree ≤ n → y ∈ L := by
  obtain ⟨L, a, b⟩ := fin (p := p) n ⊥ inferInstance
  refine ⟨L, a, fun y h => b ℚ_[p]⟮y⟯ (adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)) bot_le ?_ (mem_adjoin_simple_self _ y)⟩
  rw [adjoin.finrank (Algebra.IsIntegral.isIntegral _)]; omega

theorem exists_norm_pow_sub_one_le_of_isCompact (u : PadicAlgCl p) (hu : ‖u‖ = 1) (C : Set (PadicAlgCl p)) (hC : IsCompact C) (h : ∀ n : ℕ, u ^ n ∈ C) :
    ∀ ε > 0, ∃ M, 1 ≤ M ∧ ‖u ^ M - 1‖ ≤ ε := by
  intro ε hε
  obtain ⟨a, -, φ, hφ, hl⟩ := hC.tendsto_subseq h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hl.cauchySeq ε hε
  have h1 := hφ (Nat.lt_add_one N)
  refine ⟨φ (N + 1) - φ N, by omega, ?_⟩
  have := (hN (N + 1) (by omega)).le
  simp only [Function.comp, dist_eq_norm] at this
  rwa [← Nat.sub_add_cancel h1.le, pow_add, ← sub_one_mul, norm_mul, norm_pow, hu, one_pow, mul_one] at this
end PadicSections.G.FunctionFieldLanglands.KrasnerApproximation
