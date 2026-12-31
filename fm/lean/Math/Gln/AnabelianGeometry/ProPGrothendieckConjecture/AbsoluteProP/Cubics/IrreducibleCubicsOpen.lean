import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.IsomorphicRings

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial Filter Topology

theorem monicCubic_natDegree_eq_three {K : Type} [Field K] (c : K × K × K) : (cb c).natDegree = 3 := by
  unfold cb
  compute_degree!

theorem monicCubic_monic {K : Type} [Field K] (c : K × K × K) : (cb c).Monic := by
  unfold cb
  monicity!

theorem eval_monicCubic {K : Type} [Field K] (c : K × K × K) (x : K) : (cb c).eval x = x ^ 3 + c.1 * x ^ 2 + c.2.1 * x + c.2.2 := by
  simp [cb]

theorem irreducible_monicCubic_iff {K : Type} [Field K] (c : K × K × K) : Irreducible (cb c) ↔ ∀ x, (cb c).eval x ≠ 0 := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [monicCubic_natDegree_eq_three]; norm_num) (by rw [monicCubic_natDegree_eq_three]), Multiset.eq_zero_iff_forall_notMem]
  exact forall_congr' fun x => by rw [mem_roots (monicCubic_monic c).ne_zero]; rfl

theorem norm_root_monicCubic_le {K : Type} [NormedField K] (c : K × K × K) (x : K) (h : (cb c).eval x = 0) : ‖x‖ ≤ 3 * ‖c‖ + 1 := by
  by_contra hx
  rw [not_le] at hx
  have h0 := norm_nonneg c
  have h1 : ‖c.1‖ ≤ ‖c‖ := norm_fst_le c
  have h2 : ‖c.2.1‖ ≤ ‖c‖ := (norm_fst_le c.2).trans (norm_snd_le c)
  have h3 : ‖c.2.2‖ ≤ ‖c‖ := (norm_snd_le c.2).trans (norm_snd_le c)
  have e : x ^ 3 = -(c.1 * x ^ 2 + c.2.1 * x + c.2.2) := by
    rw [eval_monicCubic] at h
    linear_combination h
  have n := congrArg norm e
  rw [norm_neg, norm_pow] at n
  have m := norm_add₃_le (a := c.1 * x ^ 2) (b := c.2.1 * x) (c := c.2.2)
  rw [norm_mul, norm_mul, norm_pow, ← n] at m
  have x1 : 1 < ‖x‖ := by linarith
  have x2 : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
  have x3 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
  have a1 : ‖c.1‖ * ‖x‖ ^ 2 ≤ ‖c‖ * ‖x‖ ^ 2 := by gcongr
  have a2 : ‖c.2.1‖ * ‖x‖ ≤ ‖c‖ * ‖x‖ ^ 2 := by gcongr
  have a3 : ‖c.2.2‖ ≤ ‖c‖ * ‖x‖ ^ 2 := by nlinarith
  have a4 : (3 * ‖c‖ + 1) * ‖x‖ ^ 2 ≤ ‖x‖ * ‖x‖ ^ 2 := by gcongr
  nlinarith

theorem eventually_irreducible_monicCubic {K : Type} [NormedField K] [ProperSpace K] (c : K × K × K) (h : Irreducible (cb c)) : ∀ᶠ d in 𝓝 c, Irreducible (cb d) := by
  rw [irreducible_monicCubic_iff] at h
  have h1 : ∀ᶠ d in 𝓝 c, ∀ x ∈ Metric.closedBall (0 : K) (3 * (‖c‖ + 1) + 1), (cb d).eval x ≠ 0 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun z : (K × K × K) × K => (cb z.1).eval z.2 := by
      simp only [eval_monicCubic]
      fun_prop
    exact hc.continuousAt.eventually_ne (h x)
  have h2 : ∀ᶠ d in 𝓝 c, ‖d‖ < ‖c‖ + 1 := continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  filter_upwards [h1, h2] with d a b
  rw [irreducible_monicCubic_iff]
  intro x hx
  have := norm_root_monicCubic_le d x hx
  exact a x (by rw [mem_closedBall_zero_iff]; linarith) hx

theorem not_countable_of_mem_nhds_padicAlgebra (p : ℕ) [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] {s : Set K} {x : K} (h : s ∈ 𝓝 x) : ¬ s.Countable := by
  intro hs
  obtain ⟨y, h1, h2⟩ := (hs.dense_compl ℚ_[p]).inter_nhds_nonempty h
  exact h1 h2

theorem uncountableCubicComplements_of (hA : CubicGroupLocallyConstant) (hM : CubicExamplesExist) (hC : IsomorphicCubicComplements) : UncountableCubicComplements := by
  intro p _ K _ _ _ hp h3
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨c, hc, -⟩ := hM p K hp h3
  have hi : Irreducible (cb c) := (monicCubic_monic c).irreducible_of_irreducible_map _ _ hc.1
  have hN := ((hA p K hp h3 c hc).and (eventually_irreducible_monicCubic c hi)).eventually_nhds
  have hb := (show ContinuousAt (fun b : K => (c.1, b, c.2.2)) c.2.1 by fun_prop).eventually hN
  obtain ⟨b, hb, hne⟩ : ∃ b, (∀ᶠ d in 𝓝 (c.1, b, c.2.2), HasIsomorphicProPGroups p (cb c) (cb d) ∧ Irreducible (cb d)) ∧ c.1 ^ 2 ≠ 3 * b := by
    by_contra hn
    push Not at hn
    refine not_countable_of_mem_nhds_padicAlgebra p hb ((Set.countable_singleton (c.1 ^ 2 / 3)).mono fun b h => ?_)
    rw [Set.mem_singleton_iff, hn b h]
    field_simp
  have hW := not_countable_of_mem_nhds_padicAlgebra p ((show ContinuousAt (fun d : K => (c.1, b, d)) c.2.2 by fun_prop).eventually hb)
  set W := {d : K | HasIsomorphicProPGroups p (cb c) (cb (c.1, b, d)) ∧ Irreducible (cb (c.1, b, d))}
  obtain ⟨Z, -, hZ, hP⟩ := exists_uncountable_pairwise_isEmpty_ringEquiv (fun d : W => Localization.Away (cb (c.1, b, d.1)))
    (fun d => ((hC p K hp (cb (c.1, b, d.1)) c.1 b hne).countable.preimage_of_injOn (f := fun y : W => y.1) Subtype.val_injective.injOn).mono
      fun y hy => And.intro y.2.2 hy) Set.univ fun h => hW (Set.countable_coe_iff.1 (Set.countable_univ_iff.1 h))
  have hj : Function.Injective fun d : W => cb (c.1, b, d.1) := fun d e h => by
    have := congrArg (eval 0) h
    simp only [eval_monicCubic] at this
    exact Subtype.ext (by simpa using this)
  refine ⟨(fun d : W => cb (c.1, b, d.1)) '' Z, fun h => hZ (Set.countable_of_injective_of_countable_image hj.injOn h), ?_, ?_⟩
  · rintro _ ⟨d, -, rfl⟩
    exact ⟨d.2.2, monicCubic_natDegree_eq_three _⟩
  · rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩ hn
    exact ⟨is_of_is_of_is_common_left d.2.1 e.2.1, hP hd he fun h => hn (by rw [h])⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
