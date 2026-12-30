import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.ScalarMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicWeakApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem open_S (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (c : ℝ) (x : Ad k) :
    IsOpen {y : Ad k | ∀ v ∈ S, ‖pv v y - pv v x‖ < c} := by
  have : {y : Ad k | ∀ v ∈ S, ‖pv v y - pv v x‖ < c} = ⋂ v ∈ S, {y : Ad k | ‖pv v y - pv v x‖ < c} := by
    ext y; simp
  rw [this]
  refine isOpen_biInter_finset fun v _ => ?_
  exact isOpen_lt (((hb.cont.2.2 v).1.sub continuous_const).norm) continuous_const

theorem smallN (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ v ∈ S, ‖(N : v.adicCompletion k)‖ < c := by
  have hU : {y : Ad k | ∀ v ∈ S, ‖pv v y - pv v 0‖ < c} ∈ 𝓝 (0 : Ad k) :=
    (open_S hb S c 0).mem_nhds (by intro v _; simpa using hc)
  obtain ⟨ε, N, hε, hN, h⟩ := hb.nhd _ hU
  obtain ⟨x, hx, hxv⟩ := hb.ex 0 (fun _ => 1) (Eventually.of_forall fun v => by simp)
  refine ⟨N, hN, fun v hv => ?_⟩
  have := h x ⟨by rw [hx]; simpa using hε.le, fun w => by rw [hxv]; simp⟩ v hv
  simpa [hxv] using this

theorem int_le (hb : AdeleComponentProperties k) (o : 𝓞 k) (v : Pl k) : ‖algebraMap k (v.adicCompletion k) (o : k)‖ ≤ 1 := by
  have h := hb.alg (o : k)
  have := (h.2.2.2 ⟨o, rfl⟩) v
  rwa [h.2.1] at this

theorem nat_le (hb : AdeleComponentProperties k) (j : ℕ) (v : Pl k) : ‖(j : v.adicCompletion k)‖ ≤ 1 := by
  have := int_le hb (j : 𝓞 k) v
  simpa using this

theorem lattice (hb : AdeleComponentProperties k) (hs : St_sa) : ∃ R : ℝ, ∀ e : EE k, ∃ o : 𝓞 k, ‖mixedEmbedding k (o : k) + e‖ ≤ R := by
  obtain ⟨h1, -, ⟨R, hR⟩, -⟩ := hs k
  refine ⟨R, fun e => ?_⟩
  obtain ⟨ξ, hξ, -⟩ := h1 (infiniteInclusion e)
  have hbx := hR hξ
  have hi : IsIntegralAdele₂ (algebraMap k (Ad k) ξ) := fun v => by
    have := hbx.2 v
    rwa [map_add, ((hb.infiniteEmbeddingComponents e).2 v), add_zero] at this
  obtain ⟨o, rfl⟩ := (hb.alg ξ).2.2.1 hi
  refine ⟨o, ?_⟩
  have := hbx.1
  rwa [map_add, (hb.infiniteEmbeddingComponents e).1, (hb.alg _).1] at this

theorem natCast_smul_mixedEmbedding (n : ℕ) (x : k) : (n : ℝ) • mixedEmbedding k x = mixedEmbedding k (n * x) := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, map_mul, map_natCast]

theorem weak_approximation_infinite_small_at_finite (hb : AdeleComponentProperties k) (hs : St_sa) (S : Finset (Pl k)) (e : EE k) (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
    ∃ η : k, ‖e - mixedEmbedding k η‖ ≤ ε ∧ ∀ v ∈ S, ‖algebraMap k (v.adicCompletion k) η‖ < c := by
  obtain ⟨R, hR⟩ := lattice hb hs
  obtain ⟨N, hN, hNv⟩ := smallN hb S (min c 1) (lt_min hc one_pos)
  set j : ℕ := ⌈R / ε⌉₊ with hj
  set m : ℕ := 1 + N * j with hm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hm0 : (0 : ℝ) < m := by rw [hm]; positivity
  have hmk : (m : k) ≠ 0 := by rw [hm]; exact_mod_cast (by omega : 1 + N * j ≠ 0)
  obtain ⟨o, ho⟩ := hR (-(((m : ℝ) / N) • e))
  refine ⟨N * o / m, ?_, fun v hv => ?_⟩
  · have key : (m : ℝ) • (e - mixedEmbedding k (N * o / m)) = (N : ℝ) • (((m : ℝ) / N) • e - mixedEmbedding k (o : k)) := by
      rw [smul_sub, smul_sub, natCast_smul_mixedEmbedding, natCast_smul_mixedEmbedding, smul_smul]
      congr 2
      · field_simp
      · field_simp
    have h2 : (m : ℝ) * ‖e - mixedEmbedding k (N * o / m)‖ = N * ‖((m : ℝ) / N) • e - mixedEmbedding k (o : k)‖ := by
      have := congrArg norm key
      rwa [norm_smul, norm_smul, Real.norm_of_nonneg hm0.le, Real.norm_of_nonneg hN0.le] at this
    have h3 : ‖((m : ℝ) / N) • e - mixedEmbedding k (o : k)‖ ≤ R := by
      rw [norm_sub_rev, sub_eq_add_neg]; exact ho
    have h4 : R ≤ ε * j := by
      have := Nat.le_ceil (R / ε)
      rw [div_le_iff₀ hε] at this; linarith
    have h5 : (m : ℝ) = 1 + N * j := by rw [hm]; push_cast; ring
    have h6 : (m : ℝ) * ‖e - mixedEmbedding k (N * o / m)‖ ≤ m * ε := by
      rw [h2]
      have h7 := mul_le_mul_of_nonneg_left (h3.trans h4) hN0.le
      refine h7.trans ?_
      rw [h5]; nlinarith
    exact le_of_mul_le_mul_left h6 hm0
  · have hNv' := hNv v hv
    have hm1 : ‖(m : v.adicCompletion k)‖ = 1 := by
      have hlt : ‖((N * j : ℕ) : v.adicCompletion k)‖ < 1 := by
        rw [Nat.cast_mul, norm_mul]
        calc _ ≤ ‖(N : v.adicCompletion k)‖ * 1 := by gcongr; exact nat_le hb j v
          _ < 1 := by rw [mul_one]; exact hNv'.trans_le (min_le_right _ _)
      rw [hm, Nat.cast_add, Nat.cast_one, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hlt.ne'),
        norm_one, max_eq_left hlt.le]
    rw [map_div₀, map_mul, map_natCast, map_natCast, norm_div, norm_mul, hm1, div_one]
    calc _ ≤ ‖(N : v.adicCompletion k)‖ * 1 := by gcongr; exact int_le hb o v
      _ < c := by rw [mul_one]; exact hNv'.trans_le (min_le_left _ _)

theorem weak_approximation_adele (hb : AdeleComponentProperties k) (hs : St_sa) (S : Finset (Pl k)) (x : Ad k) (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
    ∃ ξ : k, ‖pinf x - mixedEmbedding k ξ‖ ≤ ε ∧ ∀ v ∈ S, ‖pv v x - algebraMap k (v.adicCompletion k) ξ‖ < c := by
  obtain ⟨-, -, -, -, hd, -⟩ := hs k
  obtain ⟨⟨ξ₁, e₁⟩, h1⟩ := hd.exists_mem_open (open_S hb S c x) ⟨x, fun v _ => by simpa using hc⟩
  obtain ⟨η, h2, h3⟩ := weak_approximation_infinite_small_at_finite hb hs S (pinf x - mixedEmbedding k ξ₁) ε c hε hc
  refine ⟨ξ₁ + η, by rw [map_add, ← sub_sub]; exact h2, fun v hv => ?_⟩
  have h4 := h1 v hv
  simp only [map_add, (hb.infiniteEmbeddingComponents e₁).2 v, add_zero, (hb.alg ξ₁).2.1 v] at h4
  rw [map_add, ← sub_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (by rw [norm_neg]; exact h3 v hv))
  rwa [norm_sub_rev]

end GeneralLinearForms.Proofs₂.AdelicWeakApproximation
