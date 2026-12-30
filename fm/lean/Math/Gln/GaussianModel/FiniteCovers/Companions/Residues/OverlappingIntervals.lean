import Gln.GaussianModel.FiniteCovers.Rigidity.Purity.PlaceFilter
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Densities

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Residues
open GaussianFoundations GaussianFoundations.Motives Filter Topology MeasureTheory Rigid Rigid.Purity
open Integers (PrimePlace window HoldsForMostPlaces)
open SlidingFunctions (weights)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z) {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_opens {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] (V : Submodule ℚ_[ℓ] C(X, ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] V] :
    ∃ U : X → Set X, (∀ σ, IsOpen (U σ)) ∧ (∀ σ, σ ∈ U σ) ∧ ∀ χ : V, ∃ τ, ∀ σ, τ ∈ U σ → ∀ τ' ∈ U σ, ∀ x, ‖χ.1 x‖ ≤ ‖χ.1 τ'‖ := by
  let ev (σ : X) : V →L[ℚ_[ℓ]] ℚ_[ℓ] := (ContinuousMap.evalCLM _ σ).comp V.subtypeL
  have c : Continuous ev := (continuous_clm_apply (𝕜 := ℚ_[ℓ]) (E := V) (f := ev)).2 fun χ => χ.1.2
  refine ⟨fun σ => {τ | dist (ev τ) (ev σ) < 2⁻¹}, fun σ => (Metric.isOpen_ball (x := ev σ)).preimage c, by simp, fun χ => ?_⟩
  obtain ⟨τ, -, max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty χ.1.continuous.norm.continuousOn
  replace max : ‖χ.1‖ ≤ ‖χ.1 τ‖ := χ.1.norm_le_of_nonempty.2 fun x => max (Set.mem_univ x)
  refine ⟨τ, fun σ l τ' l' x => (χ.1.norm_coe_le_norm x).trans (le_of_not_gt fun n => ?_)⟩
  have near : ‖ev τ - ev τ'‖ < 1 := by linarith [l.out, l'.out, dist_triangle_right (ev τ) (ev τ') (ev σ), dist_eq_norm (ev τ) (ev τ')]
  have : ‖χ.1 τ - χ.1 τ'‖ < ‖χ.1‖ := lt_of_le_of_lt ((ev τ - ev τ').le_opNorm χ) (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt n) near)
  exact max.not_gt (by simpa only [sub_add_cancel] using (Padic.nonarchimedean ..).trans_lt (max_lt this n))

theorem exists_share (V : Submodule ℚ_[ℓ] C(GalQ, ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] V] :
    ∃ c > 0, ∀ χ : V, ∀ᶠ P in atTop, c ≤ window D 1 P {ω | ∀ σ, ‖χ.1 σ‖ ≤ ‖χ.1 (T.galois (T.θ ω))‖} := by
  obtain ⟨U, o, mem, max⟩ := exists_opens V
  obtain ⟨F, cover⟩ := isCompact_univ.elim_finite_subcover _ o fun σ _ => Set.mem_iUnion_of_mem σ (mem σ)
  choose a p h using fun σ => SlidingFunctions.Systems.Proof.le_window T (o σ) ⟨σ, mem σ⟩ (eventually_true _)
  refine ⟨F.inf (.ofReal <| a ·), (Finset.lt_inf_iff (by simp)).2 (by simp [p]), fun χ => ?_⟩
  obtain ⟨τ, max⟩ := max χ
  obtain ⟨σ, m, l⟩ := Set.mem_iUnion₂.1 (cover (Set.mem_univ τ))
  exact (h σ).mono fun P k => (Finset.inf_le m).trans (k.trans (measure_mono fun ω i => max σ l _ i.2))

theorem exists_most (V : Submodule ℚ_[ℓ] C(GalQ, ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] V] (ψ : PrimePlace L → ℚ_[ℓ])
    (h : ∀ ξ : ℕ → ℝ, Tendsto ξ atTop atTop → ∃ (χ : V) (e : ℕ → ℕ), StrictMono e ∧
      ∀ B, ∀ ε > 0, Rarely D (ξ ∘ e) B fun _ ω => ε < dist (ψ ω) (χ.1 (T.galois (T.θ ω)))) :
    ∃ χ : V, ∀ ε > 0, HoldsForMostPlaces D fun ω => dist (ψ ω) (χ.1 (T.galois (T.θ ω))) ≤ ε := by
  obtain ⟨χ, e₀, m₀, first⟩ := h _ tendsto_natCast_atTop_atTop
  obtain ⟨c, pos, share⟩ := exists_share T V
  obtain ⟨a, p, lt⟩ := exists_between pos
  refine ⟨χ, fun ε pε len => ?_⟩
  let W (B x : ℝ) := weights D {ω | |Real.log ω.1 - x| ≤ B ∧ ε < dist (ψ ω) (χ.1 (T.galois (T.θ ω)))}
  have key (B) : Tendsto (W B) (atTop ⊓ 𝓟 {x | W 1 x ≤ a}) (𝓝 0) := tendsto_of_subseq_tendsto fun ξ t => by
    obtain ⟨r, low⟩ := tendsto_inf.1 t
    obtain ⟨χ', e, m, k⟩ := h ξ r
    have near (σ) : ‖χ'.1 σ - χ.1 σ‖ ≤ ε := le_of_not_gt fun n => lt.not_ge <| ge_of_tendsto (by simpa only [add_zero] using Tendsto.const_add a (k 1 ε pε)) <| by
      filter_upwards [m.tendsto_atTop.eventually ((tendsto_principal.1 low).and (r.eventually (share (χ' - χ))))] with j ⟨l, s⟩
      rw [SlidingFunctions.window_eq_restrict, Measure.restrict_apply' (SlidingFunctions.measurableSet_prime fun p => Real.log p ∈ _)] at s
      refine s.trans (le_trans ?_ ((measure_union_le ..).trans (add_le_add l le_rfl)))
      refine measure_mono fun ω ⟨big, i⟩ => ?_
      refine and_or_left.1 ⟨abs_le.2 ⟨by linarith [i.1], by linarith [i.2]⟩, (lt_max_iff.1 ((n.trans_le (big σ)).trans_le ?_)).symm⟩
      rw [dist_comm]
      exact (dist_eq_norm (χ'.1 _) (χ.1 _)).ge.trans (dist_triangle_max ..)
    refine ⟨e, rarely_mono (k B ε pε) fun j ω => .imp_right (lt_imp_lt_of_le_imp_le fun l => (dist_triangle_max ..).trans (max_le l ?_))⟩
    exact (dist_eq_norm ..).trans_le (near _)
  have all : ∀ᶠ x in atTop, W 1 x ≤ a := by
    obtain ⟨x, start, step⟩ := (((first 1 ε pε).eventually_le_const p).and ((tendsto_natCast_atTop_atTop.comp m₀.tendsto_atTop).eventually
      (eventually_forall_ge_atTop.2 (eventually_inf_principal.1 ((key 2).eventually_le_const p))))).exists
    generalize (Nat.cast ∘ e₀ : ℕ → ℝ) x = x at start step
    have next (y z) (l : x ≤ y) (w : W 1 y ≤ a) (d : |z - y| ≤ 1) : W 1 z ≤ a :=
      le_trans (measure_mono fun ω => .imp_left fun _ => by linarith [abs_sub_le (Real.log ω.1) z y]) (step y l w)
    have ind (n : ℕ) : W 1 (x + n) ≤ a := by
      induction n with
      | zero => simpa using start
      | succ n i => exact next _ _ (by simp) i (by simp)
    filter_upwards [eventually_ge_atTop x] with y l
    exact next _ _ (by simp) (ind ⌊y - x⌋₊) (by rw [← sub_sub]; exact Nat.abs_sub_floor_le (sub_nonneg.2 l))
  refine tendsto_nhds_bot_mono' ((key len).mono_left (le_inf le_rfl (le_principal_iff.2 all))) fun P => ?_
  rw [SlidingFunctions.window_eq_restrict, Measure.restrict_apply' (SlidingFunctions.measurableSet_prime fun p => Real.log p ∈ _)]
  exact measure_mono fun ω ⟨n, i⟩ => ⟨abs_le.2 ⟨by linarith [i.1, i.2], by linarith [i.2]⟩, not_le.1 n⟩

end FiniteCoverTheory.FrobeniusIntegralMatrices.Residues
