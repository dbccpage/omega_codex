import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Filter Topology
section
variable {K V : Type} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]

private theorem exists_norm_bound_of_injective [ProperSpace K] [CompleteSpace V] (P : V →L[K] V) {n : ℕ} (ev : V →L[K] (Fin n → K))
    (h : ∀ v, ‖v‖ ≤ max ‖P v‖ ‖ev v‖) (hi : Function.Injective P) : ∃ C : ℝ, ∀ v, ‖P v‖ ≤ 1 → ‖v‖ ≤ C := by
  by_contra hC
  push Not at hC
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have hg : ∀ k : ℕ, ∃ g : V, ‖g‖ ≤ 1 ∧ 1 / ‖c‖ ≤ ‖g‖ ∧ ‖P g‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨v, hv1, hv2⟩ := hC ((k : ℝ) + 1)
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hv2
      linarith
    obtain ⟨d, -, h1, h2, -⟩ := rescale_to_shell hc one_pos hv0
    refine ⟨d • v, h1.le, h2, ?_⟩
    rw [map_smul, norm_smul, le_div_iff₀ hk]
    rw [norm_smul] at h1
    have h3 := norm_nonneg d
    have h4 : ‖d‖ * ‖P v‖ ≤ ‖d‖ := by nlinarith
    have h5 : ‖d‖ * ((k : ℝ) + 1) ≤ ‖d‖ * ‖v‖ := by nlinarith
    nlinarith
  choose g hg1 hg2 hg3 using hg
  have hb : ∀ k, ev (g k) ∈ Metric.closedBall (0 : Fin n → K) ‖ev‖ := by
    intro k
    rw [mem_closedBall_zero_iff]
    exact ev.unit_le_opNorm _ (hg1 k)
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_closedBall (0 : Fin n → K) ‖ev‖).tendsto_subseq hb
  have hP : Tendsto (fun k => P (g k)) atTop (𝓝 0) :=
    squeeze_zero_norm hg3 tendsto_one_div_add_atTop_nhds_zero_nat
  have hT : AntilipschitzWith 1 (P.prod ev) := by
    refine AddMonoidHomClass.antilipschitz_of_bound _ fun v => ?_
    simpa [Prod.norm_def] using h v
  have hcl := (hT.isClosedEmbedding (P.prod ev).uniformContinuous).isClosedMap {v | 1 / ‖c‖ ≤ ‖v‖}
    (isClosed_le continuous_const continuous_norm)
  have hlim : Tendsto (fun k => (P.prod ev) (g (φ k))) atTop (𝓝 (0, a)) :=
    (hP.comp hφ.tendsto_atTop).prodMk_nhds ha
  obtain ⟨v, hv, hv'⟩ := hcl.mem_of_tendsto hlim (Eventually.of_forall fun k => ⟨g (φ k), hg2 _, rfl⟩)
  have h0 : P v = P 0 := by
    rw [map_zero]
    exact congrArg Prod.fst hv'
  have h1 : 1 / ‖c‖ ≤ ‖v‖ := hv
  rw [hi h0, norm_zero] at h1
  have : 0 < 1 / ‖c‖ := by positivity
  linarith

private theorem exists_finiteDimensional_invariant_containing (P : V →L[K] V) (t : Set V) (ht : t.Finite)
    (h : ∀ v ∈ t, ∃ W : Submodule K V, FiniteDimensional K W ∧ (∀ x ∈ W, P x ∈ W) ∧ v ∈ W) :
    ∃ W : Submodule K V, FiniteDimensional K W ∧ (∀ x ∈ W, P x ∈ W) ∧ ∀ v ∈ t, v ∈ W := by
  induction t, ht using Set.Finite.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨W, hW, hs, hm⟩ := ih fun v hv => h v (Set.mem_insert_of_mem _ hv)
    obtain ⟨U, hU, ht, hn⟩ := h a (Set.mem_insert _ _)
    refine ⟨W ⊔ U, inferInstance, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup (hs y hy) (ht z hz)
    · rintro v (rfl | hv)
      · exact Submodule.mem_sup_right hn
      · exact Submodule.mem_sup_left (hm v hv)

private theorem aeval_apply_eq_aeval_restrict (P : V →L[K] V) (W : Submodule K V) (hW : ∀ x ∈ W, (P : V →ₗ[K] V) x ∈ W)
    (q : Polynomial K) (v : W) :
    Polynomial.aeval P q (v : V) = (Polynomial.aeval ((P : V →ₗ[K] V).restrict hW) q v : W) := by
  have hp : ∀ (k : ℕ) (v : W), (P ^ k) (v : V) = ((((P : V →ₗ[K] V).restrict hW) ^ k) v : W) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp [hp]
end

theorem IA_holds : LocallyFinitePartFiniteDim := by
  intro K V _ _ _ _ _ _ _ P n ev h hi hl
  obtain ⟨C, hC⟩ := exists_norm_bound_of_injective P ev h hi
  let A : Set V := {v | (∃ W : Submodule K V, FiniteDimensional K W ∧ (∀ x ∈ W, P x ∈ W) ∧ v ∈ W) ∧ ‖P v‖ ≤ 1}
  have hA : TotallyBounded (ev '' A) := by
    refine (isCompact_closedBall (0 : Fin n → K) (‖ev‖ * C)).totallyBounded.subset ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact ev.le_opNorm_of_le (hC v hv.2)
  obtain ⟨t, hts, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded hA 1 one_pos
  obtain ⟨s, hsA, hsf, rfl⟩ : ∃ s ⊆ A, s.Finite ∧ ev '' s = t := by
    obtain ⟨s, h1, h2, h3⟩ := Set.exists_subset_image_finite_and.1 (⟨t, hts, htf, rfl⟩ : ∃ u ⊆ ev '' A, u.Finite ∧ u = t)
    exact ⟨s, h1, h2, h3⟩
  obtain ⟨U, hU, hUs, hsU⟩ := exists_finiteDimensional_invariant_containing P s hsf fun v hv => (hsA hv).1
  have hnear : ∀ v ∈ A, ∃ u ∈ U, ‖v - u‖ ≤ 1 := by
    intro v hv
    have := hcov ⟨v, hv, rfl⟩
    simp only [Set.mem_iUnion, Metric.mem_ball] at this
    obtain ⟨_, ⟨u, hu, rfl⟩, hd⟩ := this
    refine ⟨u, hsU u hu, (h _).trans (max_le ?_ ?_)⟩
    · rw [map_sub, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hv.2 ?_)
      rw [norm_neg]
      exact (hsA hu).2
    · rw [map_sub, ← dist_eq_norm]
      exact hd.le
  have hUs' : ∀ x ∈ U, (P : V →ₗ[K] V) x ∈ U := hUs
  have hsurj : Function.Surjective ((P : V →ₗ[K] V).restrict hUs') := by
    refine LinearMap.surjective_of_injective fun a b hab => Subtype.ext (hi ?_)
    exact congrArg Subtype.val hab
  have hle : ∀ W : Submodule K V, FiniteDimensional K W → (∀ v ∈ W, P v ∈ W) → ∀ v ∈ W, v ∈ U := by
    intro W hW hWs
    have step : ∀ x ∈ W, (∃ u ∈ U, ‖P x - u‖ ≤ 1) → ∃ u ∈ U, ‖x - u‖ ≤ 1 := by
      rintro x hx ⟨u, hu, hd⟩
      obtain ⟨w, hw⟩ := hsurj ⟨u, hu⟩
      have hw' : P w = u := congrArg Subtype.val hw
      obtain ⟨Z, hZ, hZs, hZm⟩ := exists_finiteDimensional_invariant_containing P {x, (w : V)} (Set.toFinite _) (by
        rintro v (rfl | rfl)
        · exact ⟨W, hW, hWs, hx⟩
        · exact ⟨U, hU, hUs, w.2⟩)
      obtain ⟨y, hy, hy'⟩ := hnear (x - w) ⟨⟨Z, hZ, hZs, Z.sub_mem (hZm _ (by simp)) (hZm _ (by simp))⟩, by
        rw [map_sub, hw']; exact hd⟩
      exact ⟨w + y, U.add_mem w.2 hy, by rwa [← sub_sub]⟩
    have iter : ∀ N : ℕ, ∀ x ∈ W, (∃ u ∈ U, ‖P^[N] x - u‖ ≤ 1) → ∃ u ∈ U, ‖x - u‖ ≤ 1 := by
      intro N
      induction N with
      | zero => intro x _ hx; exact hx
      | succ N ih => intro x hx hq; exact step x hx (ih _ (hWs x hx) hq)
    have all : ∀ x ∈ W, ∃ u ∈ U, ‖x - u‖ ≤ 1 := by
      intro x hx
      obtain ⟨N, hN⟩ := ((hl x).eventually (Metric.closedBall_mem_nhds (0 : V) one_pos)).exists
      exact iter N x hx ⟨0, U.zero_mem, by simpa using hN⟩
    intro v hv
    have hcl : IsClosed (U : Set V) := U.closed_of_finiteDimensional
    refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨c, hc0, hc⟩ := NormedField.exists_norm_lt K hε
    have hc' : c ≠ 0 := norm_pos_iff.1 hc0
    obtain ⟨u, hu, hd⟩ := all (c⁻¹ • v) (W.smul_mem _ hv)
    refine ⟨c • u, U.smul_mem _ hu, ?_⟩
    have : v - c • u = c • (c⁻¹ • v - u) := by rw [smul_sub, smul_inv_smul₀ hc']
    rw [dist_eq_norm, this, norm_smul]
    nlinarith
  refine ⟨((P : V →ₗ[K] V).restrict hUs').charpoly, (LinearMap.charpoly_monic _).ne_zero, ?_⟩
  intro W hW hWs v hv
  have := aeval_apply_eq_aeval_restrict P U hUs' ((P : V →ₗ[K] V).restrict hUs').charpoly ⟨v, hle W hW hWs v hv⟩
  rw [LinearMap.aeval_self_charpoly] at this
  exact this

end ProPGrothendieck.KummerCharacters₂.E
