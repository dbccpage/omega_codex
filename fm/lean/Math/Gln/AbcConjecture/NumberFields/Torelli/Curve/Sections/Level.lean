import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
open Complex Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real

namespace AbcNumberFields.Torelli.TorusLevelSections

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
private lemma symplectic_antisymm₂ (x y : W) : sy y x = -sy x y := by
  unfold sy
  rw [← inner_conj_symm x y, Complex.conj_im, neg_neg]

private lemma norm_exp_phase (n : ℕ) (t : ℝ) : ‖exp (π * I * n * t)‖ = 1 := by
  have : (π * I * n * t : ℂ) = ((π * n * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]

omit [FiniteDimensional ℂ W] in
private lemma differentiable_hol {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) :
    Differentiable ℂ (hol n s) := h.2.1

private theorem span_eq_top_of_principal {Λ : AddSubgroup W} (h : Principal Λ) :
    Submodule.span ℝ (Λ : Set W) = ⊤ := by
  let _ : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
  by_contra hS
  have hne : (Submodule.span ℝ (Λ : Set W))ᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set v : W := -(I • u) with hv
  have hsy : ∀ y ∈ Λ, sy v y = 0 := by
    intro y hy
    have h0 : inner ℝ u y = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hy) hu |> fun e => by
        rw [real_inner_comm]; exact e
    rw [real_inner_eq_re_inner ℂ] at h0
    simp only [sy, hv, inner_neg_left, inner_smul_left, conj_I]
    simpa using h0
  have hmem : ∀ t : ℝ, (t : ℂ) • v ∈ Λ := by
    intro t
    refine (h.2 _).2 fun y hy => ⟨0, ?_⟩
    simp only [sy] at hsy ⊢
    have := hsy y hy
    simp [this]
  have := h.1
  let f : ℝ → Λ := fun t => ⟨(t : ℂ) • v, hmem t⟩
  have hf : Continuous f := (continuous_ofReal.smul continuous_const).subtype_mk _
  have h10 : f 1 = f 0 := PreconnectedSpace.constant inferInstance hf
  have hv0 : v = 0 := by simpa [f] using congrArg Subtype.val h10
  apply hu0
  simpa [hv, I_ne_zero] using hv0

omit [FiniteDimensional ℂ W] in
private theorem level_of_theta {Λ : AddSubgroup W} {s : W → ℂ} (h : Theta Λ s) : Level Λ 1 s :=
  ⟨h.1, h.2.1, h.2.2.1⟩

private theorem analyticAt_hol [OsgoodLemmas] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s)
    (z : W) : AnalyticAt ℂ (hol n s) z :=
  osgood isOpen_univ (differentiable_hol h).differentiableOn z (mem_univ z)

omit [FiniteDimensional ℂ W] in
private theorem continuous_of_level {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) :
    Continuous s := by
  have e : s = fun z => exp (-(π * n * ((‖z‖ ^ 2 : ℝ) : ℂ) / 2)) * hol n s z := by
    funext z
    simp only [hol]
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  rw [e]
  exact (by fun_prop : Continuous fun z : W => exp (-(π * n * ((‖z‖ ^ 2 : ℝ) : ℂ) / 2))).mul
    (differentiable_hol h).continuous

omit [FiniteDimensional ℂ W] in
private theorem norm_add_of_mem {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) {l : W}
    (hl : l ∈ Λ) (z : W) : ‖s (z + l)‖ = ‖s z‖ := by
  obtain ⟨⟨χ, hχ⟩, -, -⟩ := h
  rw [(hχ l hl).2 z, norm_mul, norm_mul, (hχ l hl).1, norm_exp_phase, one_mul, one_mul]

omit [FiniteDimensional ℂ W] in
private lemma hol_add_eq {Λ : AddSubgroup W} {n : ℕ} {s χ : W → ℂ} (hχ : Sec Λ n χ s) {l : W}
    (hl : l ∈ Λ) (z : W) :
    hol n s (z + l) = χ l * exp (π * n * ((‖l‖ ^ 2 : ℝ) : ℂ) / 2) * exp (π * n * ⟪l, z⟫_ℂ) *
      hol n s z := by
  simp only [hol]
  rw [(hχ l hl).2 z]
  have h1 : ‖z + l‖ ^ 2 = ‖l‖ ^ 2 + 2 * (⟪l, z⟫_ℂ).re + ‖z‖ ^ 2 := by
    rw [add_comm z l, norm_add_sq (𝕜 := ℂ)]; rfl
  have h2 := (re_add_im ⟪l, z⟫_ℂ).symm
  have key : π * n * ((‖z + l‖ ^ 2 : ℝ) : ℂ) / 2 + π * I * n * (sy l z : ℂ) =
      π * n * ((‖l‖ ^ 2 : ℝ) : ℂ) / 2 + π * n * ⟪l, z⟫_ℂ + π * n * ((‖z‖ ^ 2 : ℝ) : ℂ) / 2 := by
    rw [h1]
    simp only [sy]
    generalize ⟪l, z⟫_ℂ = a at h2 ⊢
    push_cast
    linear_combination (-(π : ℂ) * n) * h2
  calc exp (π * n * ((‖z + l‖ ^ 2 : ℝ) : ℂ) / 2) * (χ l * exp (π * I * n * (sy l z : ℂ)) * s z)
      = χ l * s z * exp (π * n * ((‖z + l‖ ^ 2 : ℝ) : ℂ) / 2 + π * I * n * (sy l z : ℂ)) := by
        rw [exp_add]; ring
    _ = _ := by rw [key, exp_add, exp_add]; ring

omit [FiniteDimensional ℂ W] in
private theorem hol_add_of_mem {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) {l : W}
    (hl : l ∈ Λ) : ∃ r : ℂ, r ≠ 0 ∧ ∀ z, hol n s (z + l) = r * exp (π * n * ⟪l, z⟫_ℂ) * hol n s z := by
  obtain ⟨⟨χ, hχ⟩, -, -⟩ := h
  refine ⟨χ l * exp (π * n * ((‖l‖ ^ 2 : ℝ) : ℂ) / 2), ?_, hol_add_eq hχ hl⟩
  refine mul_ne_zero (fun h0 => ?_) (exp_ne_zero _)
  have := (hχ l hl).1
  rw [h0, norm_zero] at this
  exact zero_ne_one this

omit [FiniteDimensional ℂ W] in
private theorem correctedLogDeriv_add_of_mem {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) {l : W}
    (hl : l ∈ Λ) (v : W) {z : W} (hz : s z ≠ 0) : logNormSqDeriv n s v (z + l) = logNormSqDeriv n s v z := by
  obtain ⟨r, hr, hadd⟩ := hol_add_of_mem h hl
  have hd := differentiable_hol h
  have hfun : (fun w => hol n s (w + l)) = fun w => r * exp (π * n * ⟪l, w⟫_ℂ) * hol n s w :=
    funext hadd
  have hE : HasFDerivAt (fun w => r * exp (π * n * ⟪l, w⟫_ℂ))
      (r • (exp (π * n * ⟪l, z⟫_ℂ) • ((π * n : ℂ) • innerSL ℂ l))) z :=
    ((((innerSL ℂ l).hasFDerivAt).const_mul (π * n : ℂ)).cexp).const_mul r
  have hg : HasFDerivAt (fun w => r * exp (π * n * ⟪l, w⟫_ℂ) * hol n s w) _ z :=
    hE.mul (hd z).hasFDerivAt
  have e1 : fderiv ℂ (hol n s) (z + l) v =
      r * exp (π * n * ⟪l, z⟫_ℂ) * (π * n * ⟪l, v⟫_ℂ * hol n s z + fderiv ℂ (hol n s) z v) := by
    rw [← fderiv_comp_add_right, hfun, hg.fderiv]
    simp [innerSL_apply_apply]
    ring
  have hH : hol n s z ≠ 0 := mul_ne_zero (exp_ne_zero _) hz
  have hx : exp (π * n * ⟪l, z⟫_ℂ) ≠ 0 := exp_ne_zero _
  simp only [logNormSqDeriv]
  rw [e1, hadd z, inner_add_left]
  field_simp
  ring

private theorem dense_ne_zero [OsgoodLemmas] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) :
    Dense {z | s z ≠ 0} := by
  intro x
  rw [mem_closure_iff_frequently]
  by_contra hx
  rw [not_frequently] at hx
  have hev : hol n s =ᶠ[𝓝 x] 0 := hx.mono fun y hy => by
    simp only [Set.mem_ofPred_eq, not_not] at hy
    simp [hol, hy]
  have han : AnalyticOnNhd ℂ (hol n s) univ := fun z _ => analyticAt_hol h z
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_univ : Convex ℝ (univ : Set W)).isPreconnected (mem_univ x) hev
  apply h.2.2
  funext z
  have := heq (mem_univ z)
  simp only [hol, Pi.zero_apply, mul_eq_zero, exp_ne_zero, false_or] at this
  exact this

omit [FiniteDimensional ℂ W] in
private theorem level_neg {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) :
    Level Λ n fun z => s (-z) := by
  obtain ⟨⟨χ, hχ⟩, hH, hs⟩ := h
  refine ⟨⟨fun l => χ (-l), fun l hl => ⟨(hχ (-l) (neg_mem hl)).1, fun x => ?_⟩⟩, ?_, ?_⟩
  · beta_reduce
    rw [neg_add, (hχ (-l) (neg_mem hl)).2 (-x)]
    simp [sy]
  · have e : (fun z : W => exp (π * n * ((‖z‖ ^ 2 : ℝ) : ℂ) / 2) * s (-z)) =
        fun z => hol n s (-z) := by
      funext z; simp [hol, norm_neg]
    show Differentiable ℂ (fun z : W => exp (π * n * ((‖z‖ ^ 2 : ℝ) : ℂ) / 2) * s (-z))
    rw [e]
    exact (show Differentiable ℂ (hol n s) from hH).comp differentiable_id.neg
  · intro h0
    apply hs
    funext z
    simpa using congrFun h0 (-z)

omit [FiniteDimensional ℂ W] in
private theorem level_shift {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (e : W) :
    Level Λ n fun z => exp (π * I * n * sy e z) * s (z - e) := by
  obtain ⟨⟨χ, hχ⟩, hH, hs⟩ := h
  refine ⟨⟨fun l => χ l * exp (π * I * n * ((2 * sy e l : ℝ) : ℂ)),
    fun l hl => ⟨?_, fun x => ?_⟩⟩, ?_, ?_⟩
  · rw [norm_mul, (hχ l hl).1, norm_exp_phase, one_mul]
  · beta_reduce
    have hx : x + l - e = (x - e) + l := by abel
    rw [hx, (hχ l hl).2 (x - e)]
    have h1 : sy e (x + l) = sy e x + sy e l := by simp [sy]
    have h2 : sy l (x - e) = sy l x + sy e l := by
      have : sy l e = -sy e l := symplectic_antisymm₂ e l
      simp only [sy, inner_sub_right, sub_im] at this ⊢
      linarith
    rw [h1, h2]
    calc exp (π * I * n * ((sy e x + sy e l : ℝ) : ℂ)) *
          (χ l * exp (π * I * n * ((sy l x + sy e l : ℝ) : ℂ)) * s (x - e))
        = χ l * s (x - e) * (exp (π * I * n * ((sy e x + sy e l : ℝ) : ℂ)) *
            exp (π * I * n * ((sy l x + sy e l : ℝ) : ℂ))) := by ring
      _ = χ l * s (x - e) * (exp (π * I * n * ((2 * sy e l : ℝ) : ℂ)) *
            exp (π * I * n * (sy l x : ℂ) + π * I * n * (sy e x : ℂ))) := by
          congr 1; rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
      _ = _ := by rw [exp_add]; ring
  · have key : ∀ z : W, exp (π * n * ((‖z‖ ^ 2 : ℝ) : ℂ) / 2) * (exp (π * I * n * sy e z) * s (z - e)) =
        exp (π * n * innerSL ℂ e z - π * n * ((‖e‖ ^ 2 : ℝ) : ℂ) / 2) * hol n s (z - e) := by
      intro z
      have h1 : ‖z - e‖ ^ 2 = ‖e‖ ^ 2 - 2 * (⟪e, z⟫_ℂ).re + ‖z‖ ^ 2 := by
        rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ)]; rfl
      have h2 := (re_add_im ⟪e, z⟫_ℂ).symm
      simp only [hol, innerSL_apply_apply, sy]
      rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, h1]
      congr 2
      generalize ⟪e, z⟫_ℂ = a at h2 ⊢
      push_cast
      linear_combination (-(π : ℂ) * n) * h2
    show Differentiable ℂ
      (fun z : W => exp (π * n * ((‖z‖ ^ 2 : ℝ) : ℂ) / 2) * (exp (π * I * n * sy e z) * s (z - e)))
    simp only [key]
    exact ((((innerSL ℂ e).differentiable.const_mul _).sub_const _).cexp).mul
      ((show Differentiable ℂ (hol n s) from hH).comp (differentiable_id.sub_const e))
  · intro h0
    apply hs
    funext z
    have := congrFun h0 (z + e)
    simpa [exp_ne_zero] using this

omit [FiniteDimensional ℂ W] in
private theorem level_restrict {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s)
    (K : Submodule ℂ W) {w : W} (hw : w ∈ Kᗮ) (h0 : ∃ y ∈ K, s (y + w) ≠ 0) :
    Level (Λ.comap K.subtype.toAddMonoidHom) n fun y : K => s (y + w) := by
  obtain ⟨⟨χ, hχ⟩, hH, -⟩ := h
  refine ⟨⟨fun l => χ l, fun l hl => ?_⟩, ?_, ?_⟩
  · have hl' : (l : W) ∈ Λ := hl
    refine ⟨(hχ _ hl').1, fun x => ?_⟩
    beta_reduce
    have hx : ((x + l : K) : W) + w = ((x : W) + w) + l := by push_cast; abel
    rw [hx, (hχ _ hl').2]
    have hlw : sy (l : W) w = 0 := by
      simp [sy, Submodule.inner_right_of_mem_orthogonal l.2 hw]
    have : sy (l : W) ((x : W) + w) = sy l x := by
      simp only [sy, inner_add_right, add_im] at hlw ⊢
      rw [hlw, add_zero]; rfl
    rw [this]
  · have key : ∀ y : K, exp (π * n * ((‖y‖ ^ 2 : ℝ) : ℂ) / 2) * s (y + w) =
        exp (-(π * n * ((‖w‖ ^ 2 : ℝ) : ℂ) / 2)) * hol n s (K.subtypeL y + w) := by
      intro y
      have h1 : ‖(y : W) + w‖ ^ 2 = ‖y‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ), Submodule.inner_right_of_mem_orthogonal y.2 hw]
        simp
      simp only [hol, Submodule.subtypeL_apply, h1]
      rw [← mul_assoc, ← exp_add]
      congr 2
      push_cast
      ring
    show Differentiable ℂ (fun y : K => exp (π * n * ((‖y‖ ^ 2 : ℝ) : ℂ) / 2) * s (y + w))
    simp only [key]
    exact ((show Differentiable ℂ (hol n s) from hH).comp
      (K.subtypeL.differentiable.add_const w)).const_mul _
  · obtain ⟨y, hy, hs⟩ := h0
    intro hf
    exact hs (congrFun hf ⟨y, hy⟩)

end AbcNumberFields.Torelli.TorusLevelSections

namespace AbcNumberFields.Torelli

open TorusLevelSections in
theorem thetaLevelLemmas_holds : ThetaLevelLemmasOf := by
  intro _
  exact
    { Principal_span := span_eq_top_of_principal
      Theta_level := level_of_theta
      Level_analytic := analyticAt_hol
      Level_continuous := continuous_of_level
      Level_norm_add := norm_add_of_mem
      Level_hol_add := hol_add_of_mem
      Level_logDerivFunction_add := correctedLogDeriv_add_of_mem
      Level_dense := dense_ne_zero
      Level_neg := level_neg
      Level_shift := level_shift
      Level_restrict := level_restrict }

end AbcNumberFields.Torelli
