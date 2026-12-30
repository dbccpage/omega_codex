import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part06
noncomputable section
open Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem firstRingLemma_of_convex (_ : Cvx) : AnnulusLoopsArePowersOfCircle := by
  intro c z R hR h0 hc u γ δ hγ hδ
  let d : C(unitInterval, {w : ℂ // w ≠ 0}) :=
    ⟨fun s => ⟨(δ s).1 - z, fun e => h0 (by simpa [e] using hδ s)⟩, by fun_prop⟩
  obtain ⟨θ, h1, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts d (Complex.log (d 0).1)
    (Subtype.ext (Complex.exp_log (d 0).2).symm)
  have h1 : ∀ s, Complex.exp (θ s) = (δ s).1 - z := fun s => congrArg Subtype.val (congrFun h1 s)
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp (θ 1) = Complex.exp (θ 0) by
    rw [h1, h1, δ.source, δ.target])
  let K : Set ℂ := Complex.reLm ⁻¹' (Real.exp ⁻¹' R)
  have hK : Convex ℝ K := (hR.preimage_mono Real.exp_monotone).convex.linear_preimage _
  have mK : ∀ w, w ∈ K ↔ ‖Complex.exp w‖ ∈ R := fun w => by rw [Complex.norm_exp]; rfl
  have tK : ∀ s, θ s ∈ K := fun s => (mK _).2 (by rw [h1]; exact hδ s)
  have := hK.contractibleSpace ⟨_, tK 0⟩
  let E : C(K, Subtype c) := ⟨fun w => ⟨z + Complex.exp w.1, hc _ (by simpa using (mK _).1 w.2)⟩, by fun_prop⟩
  let a : ℝ → K := fun r => ⟨θ 0 + r * (2 * Real.pi * Complex.I), by simpa [K] using tK 0⟩
  have ca : Continuous a := Continuous.subtype_mk (by fun_prop) _
  let f : ℝ → PathGroupoidUniversalGroup (Subtype c) := fun r => umap E (discretePathClass (PathConnectedSpace.somePath (a 0) (a r)))
  have st : ∀ n : ℤ, f ((n + 1 : ℤ) : ℝ) = discretePathClass γ * f n := fun n => by
    let p : Path (a n) (a ((n + 1 : ℤ) : ℝ)) := ⟨⟨fun s => a (n + s), by fun_prop⟩, by simp, by simp⟩
    have : discretePathClass γ = umap E (discretePathClass p) := by
      rw [discretePathMap_discretePathClass₂]
      refine discretePathClass_congr₃ _ _ fun s => Subtype.ext ?_
      show _ = z + Complex.exp (θ 0 + ((n + s : ℝ) : ℂ) * _)
      rw [hγ]; push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, h1, δ.source,
        mul_comm ((s : ℝ) : ℂ)]; ring
    rw [this, ← map_mul, ← ucls_path_trans]
    exact congrArg (umap E) (discretePathClass_eq_of_simplyConnected (X := K) _ _)
  have pw : ∀ n : ℤ, f n = discretePathClass γ ^ n := fun n => by
    induction n using Int.induction_on with
    | zero => simp only [f, Int.cast_zero]; rw [discretePathClass_eq_of_simplyConnected _ (Path.refl _), discretePathClass_refl₄, map_one, zpow_zero]
    | succ n ih => rw [st, ih]; group
    | pred n ih =>
      have := st (-n - 1)
      rw [sub_add_cancel, ih] at this
      rw [eq_inv_mul_of_mul_eq this.symm]; group
  refine ⟨m, (pw m) ▸ ?_⟩
  let p : Path (a 0) (a m) := ⟨⟨fun s => ⟨θ s, tK s⟩, by fun_prop⟩, Subtype.ext (by simp [a]),
    Subtype.ext (by simp [a, hm])⟩
  simp only [f]
  rw [discretePathClass_eq_of_simplyConnected _ p, discretePathMap_discretePathClass₂]
  exact discretePathClass_congr₃ _ _ fun s => Subtype.ext (by
    show _ = z + Complex.exp (θ s)
    rw [h1]; ring)

theorem thin_holds : Thin := by
  intro V _ _ U hU
  refine ⟨(niceImplication_holds V fun x W hW => ?_).2.1 U hU, fun h ha hf => ⟨?_, fun p W hW => ?_⟩⟩
  · obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 hW
    have := (convex_ball x r).contractibleSpace ⟨x, Metric.mem_ball_self r0⟩
    exact ⟨_, hr, Metric.isOpen_ball, Metric.mem_ball_self r0, inferInstance⟩
  · exact isOpen_ne_fun ha.continuousOn.restrict continuous_const
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 (hU.isOpenMap_subtype_val.image_mem_nhds hW)
  have bU : Metric.ball p.1 r ⊆ U := hr.trans (Subtype.coe_image_subset _ _)
  refine ⟨Subtype.val ⁻¹' Metric.ball p.1 r, continuous_subtype_val.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds _ r0), (preimage_mono hr).trans (preimage_image_eq _ Subtype.val_injective).le,
    IsPathConnected.preimage_coe (W := Metric.ball p.1 r ∩ {q | h q ≠ 0}) ?_ (inter_subset_left.trans bU)⟩
  obtain ⟨x, x2, x1⟩ := ((hf p p.2).and_eventually (Metric.ball_mem_nhds _ r0)).exists
  refine ⟨x, ⟨x1, x2⟩, fun y ⟨y1, y2⟩ => ?_⟩
  let l : ℂ → V := fun τ => x + τ • (y - x)
  have cl : Continuous l := by fun_prop
  let S : Set ℂ := range fun s : unitInterval => ((s : ℝ) : ℂ)
  have lS : ∀ τ ∈ S, l τ ∈ Metric.ball p.1 r := by
    rintro _ ⟨s, rfl⟩
    exact (convex_ball p.1 r).add_smul_sub_mem x1 y1 s.2
  have an : AnalyticOnNhd ℂ (h ∘ l) S := fun τ k =>
    AnalyticAt.comp (ha _ (bU (lS τ k))) (by fun_prop)
  let q : ℝ → unitInterval → ℂ := fun c s => (s : ℝ) + ((c * (s * (1 - s)) : ℝ) : ℂ) * Complex.I
  have cq : Continuous fun w : ℝ × unitInterval => q w.1 w.2 := by fun_prop
  have ev := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun c (s : unitInterval) => c ≠ 0 → l (q c s) ∈ Metric.ball p.1 r ∩ {q | h q ≠ 0}) fun s _ => by
      have t : Tendsto (fun w : ℝ × unitInterval => q w.1 w.2) (𝓝 (0, s)) (𝓝 ((s : ℝ) : ℂ)) :=
        cq.tendsto' _ _ (by simp [q])
      have e1 := (an _ ⟨s, rfl⟩).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e =>
        x2 (by simpa [l] using (an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (isPreconnected_range (by fun_prop)) ⟨s, rfl⟩ e ⟨0, rfl⟩))
      filter_upwards [t.eventually (eventually_nhdsWithin_iff.1 e1), t.eventually
        (cl.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (lS _ ⟨s, rfl⟩)))] with w a b c
      refine ⟨b, ?_⟩
      by_cases k : q w.1 w.2 = (s : ℝ)
      · have := congrArg Complex.im k
        simp only [q, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add,
          mul_eq_zero, c, false_or, sub_eq_zero] at this
        rcases this with j | j
        · simpa [l, q, j] using x2
        · simpa [l, q, ← j] using y2
      · exact a k
  obtain ⟨c, c1, c2⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  exact ⟨⟨⟨fun s => l (q c s), by fun_prop⟩, by simp [l, q], by simp [l, q]⟩, fun s => c1 s trivial c2⟩

end PadicSections.GrothendieckTeichmullerTheory.T
