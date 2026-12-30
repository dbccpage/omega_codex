import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.ImageOfImmersion

open Filter Topology MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E

theorem sep {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Set E} (hA : A.Finite) (h : ∀ v ∈ A, v ≠ 0) :
    ∃ a : E →L[ℂ] ℂ, ∀ v ∈ A, a v ≠ 0 := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert v A _ hA ih =>
    obtain ⟨a, ha⟩ := ih fun u hu => h u (Or.inr hu)
    obtain ⟨b, hb⟩ := SeparatingDual.exists_ne_zero (R := ℂ) (h v (Or.inl rfl))
    have h1 : ∀ᶠ z : E →L[ℂ] ℂ in 𝓝 a, ∀ u ∈ A, z u ≠ 0 := hA.eventually_all.2 fun u hu =>
      (ContinuousLinearMap.apply ℂ ℂ u).continuous.continuousAt.eventually_ne (ha u hu)
    obtain ⟨z, h2, h3⟩ := ((polynomialFunction_frequently_ne_zero (pol_lin (ContinuousLinearMap.apply ℂ ℂ v)) (w := b) hb a).and_eventually h1).exists
    refine ⟨z, ?_⟩
    rintro u (rfl | hu)
    · exact h2
    · exact h3 u hu

variable {σ W : Type} [Fintype σ] [NormedAddCommGroup W] [NormedSpace ℂ W] {r : ℕ} {D : Set W} {Φ : W → σ → ℂ}
  {T : (σ → ℂ) →L[ℂ] Fin (r + 1) → ℂ} [FiniteDimensional ℂ W] {d : (Fin (r + 1) → ℂ) → ℂ} {c : ℝ} {δ : ℕ}

theorem Sit.nm (h : Sit D Φ T) (g : Gd (Φ '' D) T d c δ) (a : (σ → ℂ) →L[ℂ] ℂ) :
    ∃ G, IsNormOverSheets (Φ '' D) T d a G ∧ ∃ F ∈ Idl (Φ '' D), ∀ z, eval z F = G (T z, a z) := by
  obtain ⟨G, hG⟩ := g.nm a
  obtain ⟨F, hF⟩ := pol_mv (pol_comp hG.1 (T.prod a) 0)
  obtain ⟨Q, hQ⟩ := pol_mv (pol_comp g.pol T 0)
  simp only [zero_add, ContinuousLinearMap.prod_apply] at hF hQ
  refine ⟨G, hG, F, ?_, hF⟩
  refine ((isPrime_vanishingIdeal_image h.op h.cn (h.pt.imp fun _ a => a.1) h.an).mem_or_mem (x := Q) fun x hx => ?_).resolve_left fun e => ?_
  · rw [map_mul, hF, hQ, mul_eq_zero, or_iff_not_imp_left]
    intro e
    obtain ⟨S, hS, -⟩ := g.fin _ e
    rw [hG.2 _ _ S e hS]
    exact Finset.prod_eq_zero ((Set.ext_iff.1 hS x).2 ⟨hx, rfl⟩) (sub_self _)
  · obtain ⟨η, hη⟩ := g.ne
    exact hη (h.ind g.pol (fun x hx => (hQ x).symm.trans (e x hx)) η)

theorem Sit.onto (h : Sit D Φ T) (η) : ∃ x ∈ closure (Φ '' D), T x = η := by
  obtain ⟨d, c, δ, g⟩ := h.gd
  obtain ⟨G, hG, F, hF, e⟩ := h.nm g 0
  have h1 : (fun η => G (η, 0)) ∈ Pol (Fin (r + 1) → ℂ) := by
    simpa using pol_comp hG.1 (ContinuousLinearMap.inl ℂ (Fin (r + 1) → ℂ) ℂ) 0
  obtain ⟨x, hx, a, -⟩ := g.root hG (h.ind h1 (fun x hx => (e x).symm.trans (hF x hx)) η)
  exact ⟨x, hx, a⟩

theorem Sit.fib (h : Sit D Φ T) (η) : {x | x ∈ closure (Φ '' D) ∧ T x = η}.Finite := by
  obtain ⟨d, c, δ, g⟩ := h.gd
  choose G hG F hF e using fun i => h.nm g (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) i)
  refine (Set.Finite.pi' fun i => g.roots (hG i) η).subset ?_
  rintro x ⟨hx, rfl⟩ i
  exact (e i x).symm.trans (eval_eq_zero_of_mem_closure (hF i) hx)

theorem Sit.dense (h : Sit D Φ T) {y : σ → ℂ} (hy : ∀ F ∈ Idl (Φ '' D), eval y F = 0) : y ∈ closure (Φ '' D) := by
  by_contra hn
  obtain ⟨a, ha⟩ := sep ((h.fib (T y)).image (· - y)) (by
    rintro _ ⟨x, hx, rfl⟩ e
    exact hn (sub_eq_zero.1 e ▸ hx.1))
  obtain ⟨d, c, δ, g⟩ := h.gd
  obtain ⟨G, hG, F, hF, e⟩ := h.nm g a
  obtain ⟨x, hx, h1, h2⟩ := g.root hG ((e y).symm.trans (hy F hF))
  exact ha _ ⟨x, ⟨hx, h1⟩, rfl⟩ (by simp [h2])

theorem Sit.simple (h : Sit D Φ T) {y : σ → ℂ} (hy : y ∈ Φ '' D) {U : Set (σ → ℂ)} (hU : U ∈ 𝓝 y) (hi : Set.InjOn T (Φ '' D ∩ U))
    {v : σ → ℂ} (hv : T v = 0) (hd : ∀ F ∈ Idl (Φ '' D), fderiv ℂ (ev F) y v = 0) : v = 0 := by
  by_contra hn
  have hA := (h.fib (T y)).subset (Set.sdiff_subset (t := {y}))
  obtain ⟨a, ha⟩ := sep ((hA.image (· - y)).insert v) (by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact hn
    · exact sub_ne_zero.2 hx.2)
  obtain ⟨d, c, δ, g⟩ := h.gd
  obtain ⟨G, hG, F, hF, e⟩ := h.nm g a
  obtain ⟨κ, h0, h1⟩ := g.simple hG hU hi hA (fun x hx e => or_iff_not_imp_left.2 fun n => ⟨⟨hx, e⟩, n⟩)
    fun x hx e => ha _ (Or.inr ⟨x, hx, rfl⟩) (by simp [e])
  have av := ha v (Or.inl rfl)
  have h2 := ev_line F y ((a v)⁻¹ • v)
  rw [map_smul, hd F hF, smul_zero] at h2
  have h3 := h2.isLittleO.def (half_pos h0)
  obtain ⟨t, ⟨h4, h5⟩, h6⟩ := ((h1.and (h3.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  have h7 : 0 < ‖t‖ := norm_pos_iff.2 h6
  rw [zero_smul, add_zero, hF y hy, e] at h5
  simp only [map_add, map_smul, hv, smul_zero, add_zero, sub_zero, smul_eq_mul, inv_mul_cancel₀ av, mul_one, mul_zero] at h5
  nlinarith

theorem cone_bd {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ E]
    {N : Set E} (hN : ∀ x ∈ N, ∀ a : ℂ, a • x ∈ N) (T : E →L[ℂ] B) (h : ∀ x ∈ closure N, T x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ N, ‖x‖ ≤ c * ‖T x‖ := by
  haveI : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨ε, h0, h1⟩ := ((isCompact_sphere (0 : E) 1).inter_right (isClosed_closure (s := N))).exists_forall_le'
    (f := fun x => ‖T x‖) (a := 0) (by fun_prop) fun x hx => norm_pos_iff.2 fun e => by simpa [h x hx.2 e] using hx.1
  refine ⟨ε⁻¹, inv_pos.2 h0, fun x hx => ?_⟩
  by_cases e : x = 0
  · simp [e]
  have n : 0 < ‖x‖ := norm_pos_iff.2 e
  have := h1 (((‖x‖⁻¹ : ℝ) : ℂ) • x) ⟨by simp [norm_smul, n.ne'], subset_closure (hN x hx _)⟩
  simp only [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm] at this
  rw [le_inv_mul_iff₀ n] at this
  rw [le_inv_mul_iff₀ h0]
  linarith

theorem perturb {E B W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [FiniteDimensional ℂ B] (hr : Module.finrank ℂ W = Module.finrank ℂ B)
    (T : E →L[ℂ] B) (L : W →L[ℂ] E) (hL : ∀ v, L v = 0 → v = 0) {ε : ℝ} (h0 : 0 < ε) :
    ∃ S : E →L[ℂ] B, ‖S‖ < ε ∧ ∀ v, (T - S) (L v) = 0 → v = 0 := by
  obtain ⟨P, hP⟩ := (L : W →ₗ[ℂ] E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 hL)
  let e := LinearEquiv.ofFinrankEq W B hr
  let S := LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ P)
  let f : Module.End ℂ W := e.symm.toLinearMap ∘ₗ (T : E →ₗ[ℂ] B) ∘ₗ (L : W →ₗ[ℂ] E)
  have h1 : ∀ᶠ s : ℂ in 𝓝 0, ‖s • S‖ < ε := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h0)
  obtain ⟨s, h2, h3⟩ := (infinite_of_mem_nhds _ h1).exists_notMem_finite f.finite_hasEigenvalue
  refine ⟨s • S, h2, fun v hv => ?_⟩
  by_contra n
  refine h3 (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, n⟩)
  have h4 : P (L v) = v := DFunLike.congr_fun hP v
  have h5 : T (L v) = s • e (P (L v)) := sub_eq_zero.1 hv
  change e.symm (T (L v)) = _
  rw [h5, h4, map_smul, e.symm_apply_apply]

end MumfordTateTateForms.LG.LevelRing.E
