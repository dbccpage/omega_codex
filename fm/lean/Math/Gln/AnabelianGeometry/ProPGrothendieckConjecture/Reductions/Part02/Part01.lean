import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Statements.Part05

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions
open Filter Topology HilbertEigenformVarieties
theorem exists_local_left_inverse_of_immersion {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {f : E → F} {a : E}
    (h : ContDiffAt ℂ 1 f a) (i : ∀ v, fderiv ℂ f a v = 0 → v = 0) : ∃ G : F → E, ContDiffAt ℂ 1 G (f a) ∧ ∀ᶠ z in 𝓝 a, G (f z) = z := by
  obtain ⟨π, hπ⟩ := (fderiv ℂ f a).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 i)
  let p := LinearMap.toContinuousLinearMap π
  have c : ContDiffAt ℂ 1 (p ∘ f) a := p.contDiff.contDiffAt.comp a h
  have d : HasFDerivAt (p ∘ f) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) a :=
    (p.hasFDerivAt.comp a (h.differentiableAt one_ne_zero).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hπ v)
  exact ⟨c.localInverse d one_ne_zero ∘ p, ContDiffAt.comp (f := p) (f a) (c.to_localInverse d one_ne_zero) p.contDiff.contDiffAt, (c.hasStrictFDerivAt' d one_ne_zero).eventually_left_inverse⟩
theorem torusEmbeddingLifting_holds : TorusEmbeddingLifting := by
  rintro g N _ Θ B rfl hΘ h y₀ n fr
  obtain ⟨i, hi : y₀ i ≠ 0⟩ := Function.ne_iff.1 n
  have cΘ := hΘ.continuous
  have T : ∀ O : Set (TorusAmbientSpace g), IsOpen O → (∀ z, ∀ l ∈ Submodule.span ℤ (Set.range B), z - l ∈ O → z ∈ O) → (∀ z (c : ℂ), Θ z = c • y₀ → z ∈ O) →
      ∀ᶠ y in 𝓝 y₀, ∀ z (c : ℂ), Θ z = c • y → z ∈ O := fun O o a b => by
    refine (((isCompact_closedBall (0 : TorusAmbientSpace g) (∑ j, ‖B j‖)).diff o).eventually_forall_of_forall_eventually (P := fun y z => y i • Θ z ≠ Θ z i • y) fun z m => ?_).mono fun y hy z c e => ?_
    · refine (isOpen_ne_fun (f := fun q : (Fin N → ℂ) × TorusAmbientSpace g => q.1 i • Θ q.2) (g := fun q => Θ q.2 i • q.1) (by fun_prop) (by fun_prop)).mem_nhds fun e => m.2 (b z ((y₀ i)⁻¹ * Θ z i) ?_)
      rw [mul_smul, ← show y₀ i • Θ z = Θ z i • y₀ from e, inv_smul_smul₀ hi]
    · refine a z _ (ZSpan.floor B z).2 (not_not.1 fun m => hy _ ⟨mem_closedBall_zero_iff.2 (ZSpan.norm_fract_le B z), m⟩ ?_)
      obtain ⟨d, hd⟩ := ((h z).2.1 (ZSpan.fract B z)).2 (by rw [ZSpan.fract_apply, sub_sub_cancel_left]; exact neg_mem (ZSpan.floor B z).2)
      rw [hd, e]
      simp only [smul_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      ring
  obtain ⟨z₀, c₀, e₀⟩ : ∃ z, ∃ c : ℂ, Θ z = c • y₀ := by
    by_contra! k
    obtain ⟨y, ⟨z, c, e⟩, hy⟩ := (fr.and_eventually (T ∅ isOpen_empty (fun _ _ _ => id) k)).exists
    exact hy z c e
  have nz : ∀ {z y} {c : ℂ}, Θ z = c • y → c ≠ 0 := fun {z y c} e o => (h z).1 (by rw [e, o, zero_smul])
  have nm : ∀ {z y} {c : ℂ}, Θ z = c • y → (Θ z i)⁻¹ • Θ z = (y i)⁻¹ • y := fun {z y c} e => by
    rw [e, Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (nz e), mul_one]
  have n₀ : Θ z₀ i ≠ 0 := by rw [e₀]; exact mul_ne_zero (nz e₀) hi
  have ci : ContDiff ℂ 1 fun z => Θ z i := contDiff_pi.1 hΘ i
  have cF : ContDiffAt ℂ 1 (fun z => (Θ z i)⁻¹ • Θ z) z₀ := (ci.contDiffAt.inv n₀).smul hΘ.contDiffAt
  obtain ⟨G, cG, hG⟩ := exists_local_left_inverse_of_immersion cF fun v hv => (h z₀).2.2 v (fderiv ℂ (fun z => Θ z i) z₀ v * (Θ z₀ i)⁻¹) (by
    have := ((ci.differentiable one_ne_zero z₀).hasFDerivAt.smul (cF.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq (f₁ := Θ)
      ((ci.continuous.continuousAt.eventually_ne n₀).mono fun z m => (smul_inv_smul₀ m _).symm)
    rw [this.fderiv]
    simp [hv, mul_smul])
  obtain ⟨W, w1, w2, w3⟩ := eventually_nhds_iff.1 hG
  rw [nm e₀] at cG
  have cR : ContDiffAt ℂ 1 (G ∘ fun y => (y i)⁻¹ • y) y₀ := ContDiffAt.comp (f := fun y : Fin N → ℂ => (y i)⁻¹ • y) y₀ cG (((contDiff_apply ℂ ℂ i).contDiffAt.inv hi).smul contDiffAt_id)
  refine ⟨G ∘ fun y => (y i)⁻¹ • y, ((cR.eventually (by simp)).and (T (⋃ l ∈ Submodule.span ℤ (Set.range B), (· - l) ⁻¹' W)
    (isOpen_biUnion fun l _ => w2.preimage (by fun_prop)) (fun z l m a => ?_) fun z c e => ?_)).mono fun y hy => ⟨hy.1.differentiableAt one_ne_zero, fun z c e => ?_⟩⟩
  · obtain ⟨l', m', a⟩ := Set.mem_iUnion₂.1 a
    exact Set.mem_iUnion₂.2 ⟨l + l', add_mem m m', by simpa only [Set.mem_preimage, sub_sub] using a⟩
  · exact Set.mem_iUnion₂.2 ⟨z - z₀, ((h z₀).2.1 z).1 ⟨c * c₀⁻¹, by rw [e₀, mul_smul, inv_smul_smul₀ (nz e₀), e]⟩, by simpa using w3⟩
  · obtain ⟨l, m, a⟩ := Set.mem_iUnion₂.1 (hy.2 z c e)
    have k : z - l - z ∈ (Submodule.span ℤ (Set.range B)).toAddSubgroup := by rw [sub_sub_cancel_left]; exact neg_mem m
    obtain ⟨d, hd⟩ := ((h z).2.1 _).2 k
    rw [e, smul_smul] at hd
    rwa [Function.comp, ← nm hd, w1 _ a]
end ProPGrothendieck.GrothendieckReductions
