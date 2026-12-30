import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.InverseFunctionTheorem

open Filter Topology Metric
open scoped NNReal ContDiff Pointwise

namespace GeneralLinearForms.TwistedTrace
variable {A B : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]

theorem arch_pow (r : ℕ) (hr : 0 < r) (W : Set B) (hW : W ∈ 𝓝 1) : (· ^ r) '' W ∈ 𝓝 (1 : B) := by
  have d : ∀ n : ℕ, HasFDerivAt (fun t : B => t ^ n) ((n : ℝ) • ContinuousLinearMap.id ℝ B) 1 := fun n => by
    induction n with
    | zero => simpa using hasFDerivAt_const (1 : B) (1 : B)
    | succ n ih =>
      have := ih.mul' (hasFDerivAt_id (1 : B))
      simp only [pow_succ]
      refine this.congr_fderiv ?_
      ext x; simp [add_smul, add_comm]
  have c : ∀ n : ℕ, ContDiff ℝ ω fun t : B => t ^ n := fun n => contDiff_id.pow n
  obtain ⟨Φ, e, h1, -⟩ := exists_smooth_local_inverse_of_injective _ 1 _ (c r).contDiffAt (d r) fun x y h =>
    smul_right_injective B (show (r : ℝ) ≠ 0 by positivity) h
  have := Φ.image_mem_nhds h1 hW
  rw [e] at this
  simpa using this

theorem arch_h (ι : B →ₐ[ℝ] A) (σ : A →ₐ[ℝ] A) (r : ℕ) (hr : 0 < r) (inj : Function.Injective ι) (hσ : ∀ x, σ^[r] x = x) (fx : ∀ x, σ x = x ↔ ∃ y, ι y = x) :
    ∃ h : A →L[ℝ] B, h 1 = 1 ∧ (∀ x a, h (ι x * a) = x * h a) ∧ ∀ a, h (σ a) = h a := by
  obtain ⟨l, hl⟩ := ι.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have hl : ∀ x, l (ι x) = x := fun x => congr($hl x)
  let P : A →ₗ[ℝ] A := (r : ℝ)⁻¹ • ∑ i ∈ Finset.range r, (σ ^ i).toLinearMap
  have hP : ∀ a, P a = (r : ℝ)⁻¹ • ∑ i ∈ Finset.range r, (σ ^ i) a := fun a => by simp [P, LinearMap.sum_apply]
  have fi : ∀ (i : ℕ) x, (σ ^ i) (ι x) = ι x := fun i x => by rw [AlgHom.coe_pow]; exact Function.iterate_fixed ((fx _).2 ⟨x, rfl⟩) i
  have sh : ∀ a, ∑ i ∈ Finset.range r, (σ ^ (i + 1)) a = ∑ i ∈ Finset.range r, (σ ^ i) a := fun a => by
    have := Finset.sum_range_sub (fun i => (σ ^ i) a) r
    rw [Finset.sum_sub_distrib, show (σ ^ r) a = a by rw [AlgHom.coe_pow, hσ]] at this
    exact sub_eq_zero.1 (by simpa using this)
  refine ⟨(l ∘ₗ P).toContinuousLinearMap, ?_, fun x a => ?_, fun a => ?_⟩
  · show l (P 1) = 1
    rw [hP, ← hl 1]; congr 1
    simp only [map_one, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]
  · show l (P _) = x * l (P a)
    obtain ⟨y, hy⟩ := (fx (P a)).1 (by
      rw [hP, map_smul, map_sum, ← sh]; simp only [pow_succ', AlgHom.mul_apply])
    have : P (ι x * a) = ι x * P a := by simp only [hP, map_mul, fi, Finset.mul_sum, mul_smul_comm]
    rw [this, ← hy, ← map_mul, hl, hl]
  · show l (P _) = l (P a)
    rw [hP, hP, ← sh a]; simp only [pow_succ, AlgHom.mul_apply]

theorem arch_chart (ι : B →ₐ[ℝ] A) (σ : A →ₐ[ℝ] A) (fx : ∀ x, σ x = x ↔ ∃ y, ι y = x) (h : A →L[ℝ] B) (h1 : h 1 = 1) (hm : ∀ x a, h (ι x * a) = x * h a)
    (hs : ∀ a, h (σ a) = h a) : ∃ Φ : OpenPartialHomeomorph A A, (∀ z, Φ z = Ring.inverse (1 + z - ι (h z)) * ι (h z) * σ (1 + z - ι (h z))) ∧ 1 ∈ Φ.source ∧
      ∀ y ∈ Φ.target, ContDiffAt ℝ ∞ Φ.symm y := by
  have := FiniteDimensional.complete ℝ A
  let P : A →L[ℝ] A := ι.toLinearMap.toContinuousLinearMap ∘L h
  let s : A →L[ℝ] A := σ.toLinearMap.toContinuousLinearMap
  have P1 : P 1 = 1 := by simp [P, h1]
  have e1 : 1 + 1 - P 1 = ((1 : Aˣ) : A) := by simp [P1]
  have hi : ∀ x, h (ι x) = x := fun x => by simpa [h1] using hm x 1
  have c1 : ContDiff ℝ ω fun z => 1 + z - P z := (contDiff_const.add contDiff_id).sub P.contDiff
  have d1 : HasFDerivAt (fun z => 1 + z - P z) (ContinuousLinearMap.id ℝ A - P) 1 := ((hasFDerivAt_id _).const_add 1).sub P.hasFDerivAt
  have c2 : ContDiffAt ℝ ω Ring.inverse (1 + 1 - P 1) := e1 ▸ contDiffAt_ringInverse ℝ 1
  have d2 := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Aˣ)
  rw [← e1] at d2
  have d := ((d2.comp 1 d1).mul' P.hasFDerivAt).mul' (s.hasFDerivAt.comp 1 d1)
  obtain ⟨Φ, e, h2, h3⟩ := exists_smooth_local_inverse_of_injective _ 1 (s - ContinuousLinearMap.id ℝ A + P)
    (((c2.comp 1 c1.contDiffAt).mul P.contDiff.contDiffAt).mul (s.contDiff.comp c1).contDiffAt) (d.congr_fderiv (by
      ext z
      have : σ (ι (h z)) = ι (h z) := (fx _).2 ⟨_, rfl⟩
      simp [P, s, h1, this]
      abel)) ((injective_iff_map_eq_zero _).2 fun z hz => by
      have hz : σ z - z + ι (h z) = 0 := hz
      have h0 : h z = 0 := by simpa [hs, hi] using congrArg h hz
      obtain ⟨y, rfl⟩ := (fx z).1 (sub_eq_zero.1 (by simpa [h0] using hz))
      rw [hi] at h0
      rw [h0, map_zero])
  exact ⟨Φ, fun z => by rw [e]; rfl, h2, h3⟩

theorem arch_cpt {K : Set A} (hK : IsCompact K) (hu : ∀ x ∈ K, IsUnit x) : IsCompact (Units.val ⁻¹' K : Set Aˣ) := by
  have := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.isInducing.isCompact_preimage' hK hu

theorem arch_cell (ι : B →ₐ[ℝ] A) (e : Bˣ →* Aˣ) (he : ∀ x, (e x).val = ι x) (h : A →L[ℝ] B) (h1 : h 1 = 1) (hm : ∀ x a, h (ι x * a) = x * h a) (δ : ℝ) (δ0 : 0 < δ)
    (hu : ∀ x ∈ closedBall (1 : A) δ, IsUnit x) (a : A → ℝ) (ha : Continuous a) (a1 : a 1 = 1) :
    Cell e {c | h c.val = 1 ∧ c.val ∈ closedBall 1 δ} fun g => (a (ι (Ring.inverse (h g.val)) * g.val)).toNNReal := by
  have := FiniteDimensional.complete ℝ B
  have ci : Continuous ι := ι.toLinearMap.continuous_of_finiteDimensional
  have hx : ∀ x (c : Aˣ), h c.val = 1 → h (e x * c).val = x := fun x c hc => by simp [he, hm, hc]
  have cn : ∀ (g : Aˣ) (x : Bˣ), h g.val = x → ContinuousAt (fun g : Aˣ => ι (Ring.inverse (h g.val)) * g.val) g := fun g x hg =>
    (ci.continuousAt.comp (ContinuousAt.comp (g := Ring.inverse) (f := fun g : Aˣ => h g.val) (x := g) (by rw [hg]; exact NormedRing.inverse_continuousAt x)
      (h.continuous.comp Units.continuous_val).continuousAt)).mul Units.continuous_val.continuousAt
  refine ⟨⟨h1, mem_closedBall_self δ0.le⟩, ?_, fun x c hc c' hc' hxc => ?_, fun x c hc => ?_, ?_, by simp [h1, a1], ?_⟩
  · have := FiniteDimensional.proper ℝ A
    exact arch_cpt ((isCompact_closedBall 1 δ).inter_left (isClosed_eq h.continuous continuous_const)) fun x hx => hu x hx.2
  · obtain rfl : x = 1 := Units.ext ((hx x c hc.1).symm.trans hxc.1)
    simpa using hc'
  · rw [hx x c hc.1, hc.1]
    simp [he, ← mul_assoc, ← map_mul]
  · rintro _ ⟨_, ⟨x, rfl⟩, c, hc, rfl⟩
    exact (continuous_real_toNNReal.continuousAt.comp (ha.continuousAt.comp (cn _ x (hx x c hc.1)))).continuousWithinAt
  · have u1 : ∀ᶠ g : Aˣ in 𝓝 1, IsUnit (h g.val) :=
      (h.continuous.comp Units.continuous_val).continuousAt.eventually (Units.isOpen.mem_nhds (by simp [h1]))
    have u2 := (cn 1 1 h1).eventually (closedBall_mem_nhds _ δ0)
    filter_upwards [u1, u2] with g ⟨x, hg⟩ g2
    refine ⟨e x, ⟨x, rfl⟩, e x⁻¹ * g, ⟨by simp [-map_inv, he, hm, ← hg], ?_⟩, by simp⟩
    simpa [-map_inv, he, ← hg, h1] using g2

end GeneralLinearForms.TwistedTrace
