import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Affine

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric

variable {d : ℕ} {M N : RiemannDomain d} {s : (Fin d → ℂ) → M} {U : Set (Fin d → ℂ)} {x y : Fin d → ℂ}

theorem IsSection.norm_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : IsSection s U)
    (hU : Convex ℝ U) {f : M → V} (hf : ∀ p, SmoothAt ℝ f p) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ x ∈ U, ∀ ξ, ‖diff f (s x) ξ‖ ≤ c * ‖ξ‖) (hx : x ∈ U) (hy : y ∈ U) :
    ‖f (s y) - f (s x)‖ ≤ c * ‖y - x‖ :=
  hU.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x => f (s x))
    (fun _ hz => ((h.smoothAt_iff hz).1 (hf _)).differentiableAt (by simp))
    (fun z hz => h.diff_eq (f := f) hz ▸ ContinuousLinearMap.opNorm_le_bound _ hc (hb z hz)) hx hy

theorem IsSection.eqOn_of_mem {s' : (Fin d → ℂ) → M} {r r' : ℝ} (h : IsSection s (ball x r))
    (h' : IsSection s' (ball y r')) {p : M} (hp : p ∈ s '' ball x r) (hp' : p ∈ s' '' ball y r') :
    EqOn s s' (ball x r ∩ ball y r') := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, he⟩ := hp'
  obtain rfl : b = a := by rw [← h'.proj_eq b hb, he, h.proj_eq a ha]
  have ho : IsOpen (ball x r ∩ ball y r') := isOpen_ball.inter isOpen_ball
  exact (h.mono ho inter_subset_left).eqOn (h'.mono ho inter_subset_right)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected ⟨ha, hb⟩ he.symm

theorem eventually_exists_isSection {K : Set M} (hK : IsCompact K) :
    ∀ᶠ ε in 𝓝 0, ∀ p ∈ K, ∃ s, IsSection s (ball (M.proj p) ε) ∧ s (M.proj p) = p := by
  refine hK.eventually_forall_of_forall_eventually fun p _ => ?_
  obtain ⟨r, hr, h⟩ := exists_isSection_sheet p
  have hc : Continuous fun q : ℝ × M => q.1 + dist (M.proj q.2) (M.proj p) := by fun_prop
  filter_upwards [(hc.tendsto (0, p)).eventually_lt_const (u := r) (by simpa),
    (continuous_snd.tendsto ((0 : ℝ), p)).eventually (eventually_sheet_proj p)] with q h1 h2
  exact ⟨_, h.mono isOpen_ball (ball_subset_ball' h1.le), h2⟩

theorem exists_isSection_of_diff_le {δ : M → ℝ} (hδ : ∀ p, SmoothAt ℝ δ p) (hb : ∀ p ξ, ‖diff δ p ξ‖ ≤ ‖ξ‖)
    (p : M) {r : ℝ} (hr : 0 < r) (hK : IsCompact {q | δ p - r ≤ δ q}) :
    ∃ s, IsSection s (ball (M.proj p) r) ∧ s (M.proj p) = p := by
  have : Nonempty M := ⟨p⟩
  obtain ⟨n, hn, hσ⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat r).eventually (eventually_exists_isSection hK))).exists
  choose! σ hσ hσp using hσ
  have hn' : (0 : ℝ) < n := by positivity
  have hε : 0 < r / n := by positivity
  let g (k : ℕ) (x : Fin d → ℂ) := M.proj p + (k / n : ℝ) • (x - M.proj p)
  have key : ∀ k ≤ n, ∃ f : (Fin d → ℂ) → M, f (M.proj p) = p ∧ ∀ x ∈ ball (M.proj p) r,
      ContinuousAt f x ∧ M.proj (f x) = g k x ∧ δ p - k * (r / n) ≤ δ (f x) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ => p, rfl, fun x _ => ⟨continuousAt_const, by simp [g], by simp⟩⟩
    | succ k ih =>
      obtain ⟨f, hfp, hf⟩ := ih (by omega)
      have hfK : ∀ x ∈ ball (M.proj p) r, δ p - r ≤ δ (f x) := fun x hx => by
        have : k * (r / n) ≤ n * (r / n) := by gcongr; omega
        rw [mul_div_cancel₀ _ hn'.ne'] at this
        linarith [(hf x hx).2.2]
      have hg : ∀ x ∈ ball (M.proj p) r, g (k + 1) x ∈ ball (M.proj (f x)) (r / n) := fun x hx => by
        rw [mem_ball_iff_norm, (hf x hx).2.1,
          show g (k + 1) x - g k x = (n : ℝ)⁻¹ • (x - M.proj p) by simp only [g]; push_cast; module,
          norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]
        exact div_lt_div_of_pos_right (mem_ball_iff_norm.1 hx) hn'
      refine ⟨fun x => σ (f x) (g (k + 1) x), by simpa [g, hfp] using hσp p (by simp [hr.le]), fun x hx => ?_⟩
      have h := hσ _ (hfK x hx)
      refine ⟨?_, h.proj_eq _ (hg x hx), ?_⟩
      · have hc : ContinuousAt (g (k + 1)) x := by fun_prop
        refine ((h.continuousAt (hg x hx)).comp hc).congr ?_
        filter_upwards [isOpen_ball.mem_nhds hx, hc.eventually_mem (isOpen_ball.mem_nhds (hg x hx)),
          (hf x hx).1.eventually_mem (h.isOpen_image.mem_nhds ⟨_, mem_ball_self hε, hσp _ (hfK x hx)⟩)]
          with y hy h1 h2
        exact h.eqOn_of_mem (hσ _ (hfK y hy)) h2 ⟨_, mem_ball_self hε, hσp _ (hfK y hy)⟩ ⟨h1, hg y hy⟩
      · have := h.norm_sub_le (convex_ball _ _) hδ zero_le_one (fun _ _ ξ => by simpa using hb _ ξ)
          (mem_ball_self hε) (hg x hx)
        rw [hσp _ (hfK x hx), Real.norm_eq_abs, abs_le] at this
        push_cast
        linarith [this.1, (hf x hx).2.2, mem_ball_iff_norm.1 (hg x hx)]
  obtain ⟨f, hfp, hf⟩ := key n le_rfl
  exact ⟨f, ⟨isOpen_ball, fun x hx => (hf x hx).1.continuousWithinAt,
    fun x hx => by simp [(hf x hx).2.1, g, hn'.ne']⟩, hfp⟩

theorem IsMorphism.exists_lift {π : N → M} (hπ : IsMorphism π) (hp : IsProperMap π) (h : IsSection s U)
    (hU : Convex ℝ U) (hx : x ∈ U) {q : N} (hq : π q = s x) :
    ∃ s', IsSection s' U ∧ s' x = q ∧ ∀ y ∈ U, π (s' y) = s y := by
  classical
  have hl : IsLocalHomeomorph π := IsLocalHomeomorph.of_comp
    ((funext hπ.proj_eq : M.proj ∘ π = N.proj) ▸ N.isLocalHomeomorph) M.isLocalHomeomorph hπ.continuous
  have hc : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.2 <|
    hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun a _ =>
      (hp.isCompact_preimage isCompact_singleton).finite (hl.isLocalHomeomorphOn.isDiscrete_of_image
        ((finite_singleton a).subset (image_preimage_subset _ _)).isDiscrete)) hl.isLocalHomeomorphOn
  have := hU.contractibleSpace ⟨x, hx⟩
  have := h.isOpen.locallyPathConnectedSpace
  obtain ⟨f, ⟨h1, h2⟩, -⟩ := hc.existsUnique_continuousMap_lifts
    ⟨fun y : U => s y, h.continuousOn.comp_continuous continuous_subtype_val Subtype.prop⟩ ⟨x, hx⟩ q hq
  have h3 (y : U) : π (f y) = s y := congrFun h2 y
  refine ⟨fun y => if hy : y ∈ U then f ⟨y, hy⟩ else q, ⟨h.isOpen, ?_, fun y hy => ?_⟩, by simp [hx, h1],
    fun y hy => by simp [hy, h3]⟩
  · exact continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun y => by simp)
  · simp [hy, ← hπ.proj_eq, h3, h.proj_eq y hy]

section affine
variable {F : Type} [Field F] [Algebra Qbar F] {C : Coordinates F d} {ι : Qbar →+* ℂ} {R R' : AffineModel C}
  (hR : R.ring ≤ R'.ring) (hi : ∀ f ∈ R'.ring, IsIntegral R.ring f)
include hi

theorem isProperMap_restrict_of_isIntegral : IsProperMap (restrict (ι := ι) hR) := by
  have hc := (isMorphism_restrict (ι := ι) hR).continuous
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩
  obtain ⟨g, hg⟩ := R.fg
  have hgR : (g : Set F) ⊆ R.ring := hg ▸ Algebra.subset_adjoin
  obtain ⟨c, hb⟩ := hK.bddAbove_image (continuous_size g.finite_toSet).continuousOn
  refine (isCompact_of_isIntegral (hgR.trans hR) (hg ▸ hi) c).of_isClosed_subset (hK.isClosed.preimage hc)
    fun p hp f hf => ?_
  rw [← value_restrict hR p (hgR hf)]
  exact (norm_le_size _ g.finite_toSet hf).trans (hb ⟨_, hp, rfl⟩)

theorem IsSection.exists_lift {s : (Fin d → ℂ) → R.domain ι} (h : IsSection s U) (hU : Convex ℝ U) (hx : x ∈ U)
    {q : R'.domain ι} (hq : restrict hR q = s x) :
    ∃ s', IsSection s' U ∧ s' x = q ∧ ∀ y ∈ U, restrict hR (s' y) = s y :=
  (isMorphism_restrict hR).exists_lift (isProperMap_restrict_of_isIntegral hR hi) h hU hx hq

end affine

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
