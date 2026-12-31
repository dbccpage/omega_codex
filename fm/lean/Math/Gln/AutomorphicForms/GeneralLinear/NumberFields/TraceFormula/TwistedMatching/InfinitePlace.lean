import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.RealAlgebras

open Filter Topology Metric
open scoped NNReal ContDiff Pointwise Matrix.Norms.Operator Classical

namespace GeneralLinearForms.TwistedTrace

theorem arch_abs {A B : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
    (ι : B →ₐ[ℝ] A) (σ : A →ₐ[ℝ] A) (r : ℕ) (hr : 0 < r) (inj : Function.Injective ι) (hσ : ∀ x, σ^[r] x = x) (fx : ∀ x, σ x = x ↔ ∃ y, ι y = x)
    (e : Bˣ →* Aˣ) (he : ∀ x, (e x).val = ι x) (τ : Aˣ →* Aˣ) (hτ : ∀ x, (τ x).val = σ x) :
    ∃ 𝒪 ∈ 𝓝 (1 : Bˣ), ∃ C a, Cell e C a ∧ ∀ (f : Bˣ → ℂ) (F : B → ℂ), ContDiff ℝ ∞ F → (∀ g, f g = F g.val) → tsupport f ⊆ 𝒪 →
      ∃ F' : A → ℂ, ContDiff ℝ ∞ F' ∧ HasCompactSupport (fun g : Aˣ => F' g.val) ∧ ∀ γ, TestFunctionsMatchAt e τ r (fun p => τ p = p) C a f (fun g => F' g.val) γ := by
  have := FiniteDimensional.complete ℝ A
  have := FiniteDimensional.complete ℝ B
  have := FiniteDimensional.proper ℝ A
  have := FiniteDimensional.proper ℝ B
  have ci : ContDiff ℝ ∞ ι := ι.toLinearMap.toContinuousLinearMap.contDiff
  have ci' := ci.continuous
  obtain ⟨h, h1, hm, hs⟩ := arch_h ι σ r hr inj hσ fx
  have hi : ∀ x, h (ι x) = x := fun x => by simpa [h1] using hm x 1
  obtain ⟨Φ, eΦ, sΦ, dΦ⟩ := arch_chart ι σ fx h h1 hm hs
  obtain ⟨U, hU, rt⟩ := s_root A r (by
    simpa using (IsUnit.mk0 (r : ℝ) (by positivity)).map (algebraMap ℝ A))
  have cμ : Continuous fun q : A × B => q.1 - 1 + ι q.2 := by fun_prop
  have ev : ∀ᶠ q : A × B in 𝓝 (1, 1), q.1 - 1 + ι q.2 ∈ Φ.source ∧ IsUnit q.1 ∧ IsUnit q.2 ∧ ι q.2 ∈ U :=
    (cμ.continuousAt.eventually_mem (Φ.open_source.mem_nhds (by simpa using sΦ))).and <|
      ((continuous_fst.continuousAt (x := ((1 : A), (1 : B)))).eventually_mem (Units.isOpen.mem_nhds isUnit_one)).and <|
      ((continuous_snd.continuousAt (x := ((1 : A), (1 : B)))).eventually_mem (Units.isOpen.mem_nhds isUnit_one)).and <|
      (ci'.comp continuous_snd).continuousAt.eventually_mem (by simpa using hU)
  obtain ⟨δ, δ0, hδ⟩ := nhds_basis_closedBall.eventually_iff.1 ev
  rw [← closedBall_prod_same] at hδ
  have oA := mem_closedBall_self (x := (1 : A)) δ0.le
  have oB := mem_closedBall_self (x := (1 : B)) δ0.le
  have uA : ∀ x ∈ closedBall (1 : A) δ, IsUnit x := fun x hx => (@hδ (x, 1) ⟨hx, oB⟩).2.1
  have uB : ∀ x ∈ closedBall (1 : B) δ, IsUnit x ∧ ι x ∈ U := fun x hx => (@hδ (1, x) ⟨oA, hx⟩).2.2
  let a : ContDiffBump (1 : A) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let b : ContDiffBump (1 : B) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hb := closedBall_subset_closedBall (x := (1 : B)) (show δ / 2 ≤ δ by linarith)
  refine ⟨Units.val ⁻¹' ((· ^ r) '' closedBall 1 (δ / 2)), Units.continuous_val.continuousAt.preimage_mem_nhds
    (arch_pow r hr _ (closedBall_mem_nhds _ (by positivity))), _, _,
    arch_cell ι e he h h1 hm δ δ0 uA a a.continuous (a.one_of_mem_closedBall (mem_closedBall_self a.rIn_pos.le)), fun f F dF hF sf => ?_⟩
  have cs : ContDiff ℝ ∞ fun z => 1 + z - ι (h z) := (contDiff_const.add contDiff_id).sub (ci.comp h.contDiff)
  let K : Set A := {z | 1 + z - ι (h z) ∈ closedBall (1 : A) δ ∧ h z ∈ closedBall (1 : B) δ}
  have cK : IsCompact K := (((isCompact_closedBall (1 : A) δ).prod (isCompact_closedBall (1 : B) δ)).image cμ).of_isClosed_subset
    ((isClosed_closedBall.preimage cs.continuous).inter (isClosed_closedBall.preimage h.continuous))
    fun z hz => ⟨(1 + z - ι (h z), h z), hz, by simp only; abel⟩
  have sK : K ⊆ Φ.source := fun z hz => by
    have := (@hδ (1 + z - ι (h z), h z) hz).1
    rwa [show 1 + z - ι (h z) - 1 + ι (h z) = z by abel] at this
  obtain ⟨F', dF', e1, e2, cK'⟩ := arch_push Φ dΦ K cK sK (fun z => a (1 + z - ι (h z)) • b (h z) • F (h z ^ r))
    ((a.contDiff.comp cs).smul ((b.contDiff.comp h.contDiff).smul (dF.comp (h.contDiff.pow r)))) fun z hz =>
      ⟨ball_subset_closedBall (show _ ∈ ball (1 : A) a.rOut from a.support_eq ▸ left_ne_zero_of_smul hz),
        ball_subset_closedBall (show _ ∈ ball (1 : B) b.rOut from b.support_eq ▸ left_ne_zero_of_smul (right_ne_zero_of_smul hz))⟩
  have dec : ∀ y ∈ Φ '' K, ∃ c : Aˣ, (h c.val = 1 ∧ c.val ∈ closedBall 1 δ) ∧ ∃ t : Bˣ, t.val ∈ closedBall 1 δ ∧ y = (c⁻¹ * e t * τ c).val := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, hc⟩ := uA _ hz.1
    obtain ⟨t, ht⟩ := (uB _ hz.2).1
    refine ⟨c, ⟨by simp [hc, h1, hi], hc ▸ hz.1⟩, t, ht ▸ hz.2, ?_⟩
    rw [eΦ, ← hc, ← ht]; simp [he, hτ]
  refine ⟨F', dF', .intro (arch_cpt cK' fun y hy => ?_) fun g hg => by_contra fun hn => hg (e2 _ hn),
    arch_match e τ r {t | t.val ∈ closedBall 1 δ} _ _ f _ (fun x y hxy => Units.ext (inj (by rw [← he, ← he, hxy]))) (fun g => ⟨fun hg => ?_, ?_⟩) (fun g => ?_)
      (fun t ht t' ht' g hg => ?_) (fun x x' c hc c' hc' hx => ?_) (fun y hy => ?_) (fun c hc t ht => ?_) fun y hy => ?_⟩
  · obtain ⟨c, -, t, -, rfl⟩ := dec y hy
    exact Units.isUnit _
  · obtain ⟨x, hx⟩ := (fx g.val).1 (by rw [← hτ, hg])
    obtain ⟨y, hy⟩ := (fx (g⁻¹ : Aˣ).val).1 (by rw [← hτ, map_inv, hg])
    exact ⟨⟨x, y, inj (by simp [hx, hy]), inj (by simp [hx, hy])⟩, Units.ext (by rw [he, hx])⟩
  · rintro ⟨x, rfl⟩
    exact Units.ext (by rw [hτ, he]; exact (fx _).2 ⟨_, rfl⟩)
  · exact Units.ext (((show Function.Semiconj Units.val τ σ from hτ).iterate_right r g).trans (hσ _))
  · apply Units.ext
    simpa [he] using rt _ (uB _ ht).2 _ (uB _ ht').2 g.val (by simpa [he] using congrArg Units.val hg)
  · apply Units.ext
    simpa [he, hm, hc.1, hc'.1] using congrArg (fun g : Aˣ => h g.val) hx
  · obtain ⟨t, ht, hy⟩ := sf (subset_tsupport _ hy)
    obtain ⟨t, rfl⟩ := (uB _ (hb ht)).1
    exact ⟨t, hb ht, Units.ext (by simpa using hy.symm)⟩
  · have z1 : h (c.val - 1 + ι t) = t := by simp [hc.1, h1, hi]
    have z2 : 1 + (c.val - 1 + ι t) - ι t = c := by abel
    have := e1 (c.val - 1 + ι t) ⟨by rw [z1, z2]; exact hc.2, by rw [z1]; exact ht⟩
    simp only [eΦ, z1, z2] at this
    have z3 : b t • F (t.val ^ r) = f (t ^ r) := by
      rw [← Units.val_pow_eq_pow_val, ← hF]
      by_cases h0 : f (t ^ r) = 0
      · simp [h0]
      obtain ⟨t', ht', hy⟩ := sf (subset_tsupport _ h0)
      have : t.val = t' := inj (by
        simpa using rt _ (uB _ ht).2 _ (uB _ (hb ht')).2 1 (by simpa using congrArg ι hy.symm))
      rw [this, b.one_of_mem_closedBall ht', one_smul]
    rw [z3] at this
    simpa [he, hτ, hc.1, NNReal.smul_def, max_eq_left a.nonneg] using this
  · obtain ⟨c, hc, t, ht, h⟩ := dec _ (e2 _ hy)
    exact ⟨c, hc, t, ht, Units.ext h⟩

open GeneralLinearForms.RankinSelbergDefinitions in
theorem s_arch {k : Type} [Field k] [NumberField k] {K : Type} [Field K] [NumberField K] [Algebra k K] (X : CyclicTwistData k K) : St_arch X := by
  intro m
  obtain ⟨hr, hσ, -⟩ := (X.cyc m).2.1
  have inj : Function.Injective X.ιE := (injective_iff_map_eq_zero _).2 fun x hx => by rw [← norm_eq_zero, ← X.iso, hx, norm_zero]
  have it : ∀ (n : ℕ) (x : Matrix (Fin m) (Fin m) (EE K)) i j, (X.sE.mapMatrix)^[n] x i j = ((X.sE : EE K →+* EE K) ^ n) (x i j) := fun n x i j => by
    rw [RingHom.coe_pow]
    exact (show Function.Semiconj (fun x : Matrix (Fin m) (Fin m) (EE K) => x i j) X.sE.mapMatrix (X.sE : EE K →+* EE K) from fun _ => rfl).iterate_right n x
  have fx : ∀ x : Matrix (Fin m) (Fin m) (EE K), X.sE.mapMatrix x = x ↔ ∃ y, X.ιE.mapMatrix y = x := fun x => ⟨fun hx => by
    choose y hy using fun i j => (X.fix.2.1 (x i j)).1 (congrFun (congrFun hx i) j)
    exact ⟨Matrix.of y, Matrix.ext hy⟩, by
    rintro ⟨y, rfl⟩
    exact Matrix.ext fun i j => (X.fix.2.1 _).2 ⟨y i j, rfl⟩⟩
  obtain ⟨𝒪, h𝒪, C, a, hC, H⟩ := arch_abs (A := Matrix (Fin m) (Fin m) (EE K)) (B := Matrix (Fin m) (Fin m) (EE k)) X.ιE.mapMatrix X.sE.mapMatrix _ hr
    (Matrix.map_injective inj) (fun x => Matrix.ext fun i j => by rw [it, hσ]; rfl) fx
    (mp (X.ιE : EE k →+* EE K)) (fun _ => rfl) (mp (X.sE : EE K →+* EE K)) fun _ => rfl
  · refine ⟨𝒪, h𝒪, C, a, hC, fun f ⟨_, F, dF, hF⟩ sf => ?_⟩
    obtain ⟨F', d, c, M⟩ := H f F dF hF sf
    exact ⟨_, ⟨c, F', d, fun _ => rfl⟩, M⟩

end GeneralLinearForms.TwistedTrace
