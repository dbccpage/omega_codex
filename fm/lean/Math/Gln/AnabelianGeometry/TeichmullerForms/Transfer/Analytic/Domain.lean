import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric
open scoped ContDiff

structure RiemannDomain (d : ℕ) where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  proj : carrier → Fin d → ℂ
  isLocalHomeomorph : IsLocalHomeomorph proj

attribute [instance] RiemannDomain.topologicalSpace RiemannDomain.t2Space RiemannDomain.secondCountable

variable {d : ℕ} {M : RiemannDomain d}

instance instCoeSortRiemannDomainType : CoeSort (RiemannDomain d) Type := ⟨RiemannDomain.carrier⟩

variable {s s' : (Fin d → ℂ) → M} {U U' : Set (Fin d → ℂ)} {x : Fin d → ℂ} {p : M}

@[fun_prop] theorem continuous_proj : Continuous M.proj := M.isLocalHomeomorph.continuous

def sheet (p : M) : (Fin d → ℂ) → M := M.isLocalHomeomorph.localInverseAt p

@[simp] theorem sheet_proj (p : M) : sheet p (M.proj p) = p := by simp [sheet]

structure IsSection (s : (Fin d → ℂ) → M) (U : Set (Fin d → ℂ)) : Prop where
  isOpen : IsOpen U
  continuousOn : ContinuousOn s U
  proj_eq : ∀ x ∈ U, M.proj (s x) = x

theorem IsSection.mono (h : IsSection s U) (hU : IsOpen U') (hs : U' ⊆ U) : IsSection s U' :=
  ⟨hU, h.continuousOn.mono hs, fun x hx => h.proj_eq x (hs hx)⟩

theorem IsSection.continuousAt (h : IsSection s U) (hx : x ∈ U) : ContinuousAt s x :=
  h.continuousOn.continuousAt (h.isOpen.mem_nhds hx)

theorem exists_isSection_sheet (p : M) : ∃ r > 0, IsSection (sheet p) (ball (M.proj p) r) := by
  let e := M.isLocalHomeomorph.localInverseAt p
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 e.open_source (M.proj p) (by simp [e])
  exact ⟨r, hr, isOpen_ball, e.continuousOn.mono h, fun x hx =>
    M.isLocalHomeomorph.apply_localInverseAt_of_mem (h hx)⟩

theorem eventually_sheet_proj (p : M) : ∀ᶠ q in 𝓝 p, sheet p (M.proj q) = q := by
  simpa [sheet] using (M.isLocalHomeomorph.localInverseAt p).eventually_right_inverse (x := p) (by simp)

theorem eventually_proj_sheet (p : M) : ∀ᶠ x in 𝓝 (M.proj p), M.proj (sheet p x) = x := by
  obtain ⟨r, hr, h⟩ := exists_isSection_sheet p
  exact eventually_of_mem (ball_mem_nhds _ hr) h.proj_eq

theorem map_sheet_nhds (p : M) : map (sheet p) (𝓝 (M.proj p)) = 𝓝 p := by
  rw [← M.isLocalHomeomorph.map_nhds_eq, map_map]
  exact (map_congr (eventually_sheet_proj p)).trans map_id

theorem tendsto_sheet (p : M) : Tendsto (sheet p) (𝓝 (M.proj p)) (𝓝 p) := (map_sheet_nhds p).le

theorem IsSection.sheet_eq (h : IsSection s U) (hx : x ∈ U) : sheet (s x) =ᶠ[𝓝 x] s := by
  filter_upwards [(h.continuousAt hx).eventually (eventually_sheet_proj (s x)), h.isOpen.mem_nhds hx]
    with y h1 h2
  rwa [h.proj_eq y h2] at h1

theorem IsSection.map_nhds (h : IsSection s U) (hx : x ∈ U) : map s (𝓝 x) = 𝓝 (s x) := by
  rw [← map_sheet_nhds, h.proj_eq x hx, map_congr (h.sheet_eq hx)]

theorem IsSection.isOpen_image (h : IsSection s U) : IsOpen (s '' U) :=
  isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    exact h.map_nhds hx ▸ image_mem_map (h.isOpen.mem_nhds hx)

theorem IsSection.injOn (h : IsSection s U) : InjOn s U := LeftInvOn.injOn h.proj_eq

theorem IsSection.eqOn (h : IsSection s U) (h' : IsSection s' U) (hU : IsPreconnected U) (hx : x ∈ U)
    (he : s x = s' x) : EqOn s s' U :=
  (T2Space.isSeparatedMap M.proj).eqOn_of_comp_eqOn M.isLocalHomeomorph.isLocallyInjective hU
    h.continuousOn h'.continuousOn (fun y hy => (h.proj_eq y hy).trans (h'.proj_eq y hy).symm) hx he

instance instWeaklyLocallyCompactSpaceCarrier : WeaklyLocallyCompactSpace M where
  exists_compact_mem_nhds p := by
    obtain ⟨r, hr, h⟩ := exists_isSection_sheet p
    exact ⟨_, (isCompact_closedBall _ _).image_of_continuousOn
      (h.continuousOn.mono (closedBall_subset_ball (half_lt_self hr))),
      map_sheet_nhds p ▸ image_mem_map (closedBall_mem_nhds _ (half_pos hr))⟩

section smooth
variable {𝕜 V W B I : Type*} [RCLike 𝕜] [NormedSpace 𝕜 ℂ] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedField B] [NormedAlgebra 𝕜 B] {f g : M → V}

variable (𝕜) in
@[fun_prop] def SmoothAt (f : M → V) (p : M) : Prop := ContDiffAt 𝕜 ∞ (fun x => f (sheet p x)) (M.proj p)

theorem IsSection.smoothAt_iff (h : IsSection s U) (hx : x ∈ U) :
    SmoothAt 𝕜 f (s x) ↔ ContDiffAt 𝕜 ∞ (fun y => f (s y)) x := by
  rw [SmoothAt, h.proj_eq x hx]
  have := (h.sheet_eq hx).fun_comp f
  exact ⟨fun h => h.congr_of_eventuallyEq this.symm, fun h => h.congr_of_eventuallyEq this⟩

theorem SmoothAt.congr (h : SmoothAt 𝕜 f p) (he : g =ᶠ[𝓝 p] f) : SmoothAt 𝕜 g p :=
  h.congr_of_eventuallyEq (he.comp_tendsto (tendsto_sheet p))

theorem SmoothAt.continuousAt (h : SmoothAt 𝕜 f p) : ContinuousAt f p := by
  rw [ContinuousAt, ← map_sheet_nhds p, tendsto_map'_iff]
  simpa [Function.comp_def] using (ContDiffAt.continuousAt h).tendsto

theorem continuous_of_smoothAt (h : ∀ p, SmoothAt 𝕜 f p) : Continuous f :=
  continuous_iff_continuousAt.2 fun p => (h p).continuousAt

theorem SmoothAt.comp {G : V → W} (h : SmoothAt 𝕜 f p) (hG : ContDiffAt 𝕜 ∞ G (f p)) :
    SmoothAt 𝕜 (fun q => G (f q)) p :=
  ContDiffAt.comp (g := G) (M.proj p) (by simpa) h

theorem smoothAt_proj : SmoothAt 𝕜 M.proj p := contDiffAt_id.congr_of_eventuallyEq (eventually_proj_sheet p)

theorem smoothAt_pi [Fintype I] {f : M → I → V} : SmoothAt 𝕜 f p ↔ ∀ i, SmoothAt 𝕜 (f · i) p := contDiffAt_pi

@[fun_prop] theorem smoothAt_const (c : V) : SmoothAt 𝕜 (fun _ => c) p := contDiffAt_const

@[fun_prop] theorem SmoothAt.add (h : SmoothAt 𝕜 f p) (h' : SmoothAt 𝕜 g p) :
    SmoothAt 𝕜 (fun q => f q + g q) p := ContDiffAt.add h h'

@[fun_prop] theorem SmoothAt.sub (h : SmoothAt 𝕜 f p) (h' : SmoothAt 𝕜 g p) :
    SmoothAt 𝕜 (fun q => f q - g q) p := ContDiffAt.sub h h'

@[fun_prop] theorem SmoothAt.neg (h : SmoothAt 𝕜 f p) : SmoothAt 𝕜 (fun q => -f q) p := ContDiffAt.neg h

@[fun_prop] theorem SmoothAt.sum {S : Finset I} {f : I → M → V} (h : ∀ i ∈ S, SmoothAt 𝕜 (f i) p) :
    SmoothAt 𝕜 (fun q => ∑ i ∈ S, f i q) p := ContDiffAt.sum h

@[fun_prop] theorem SmoothAt.mul {f g : M → B} (h : SmoothAt 𝕜 f p) (h' : SmoothAt 𝕜 g p) :
    SmoothAt 𝕜 (fun q => f q * g q) p := ContDiffAt.mul h h'

@[fun_prop] theorem SmoothAt.pow {f : M → B} (h : SmoothAt 𝕜 f p) (n : ℕ) :
    SmoothAt 𝕜 (fun q => f q ^ n) p := ContDiffAt.pow h n

@[fun_prop] theorem SmoothAt.inv {f : M → B} (h : SmoothAt 𝕜 f p) (h0 : f p ≠ 0) :
    SmoothAt 𝕜 (fun q => (f q)⁻¹) p := h.comp (contDiffAt_inv 𝕜 h0)

@[fun_prop] theorem SmoothAt.div {f g : M → B} (h : SmoothAt 𝕜 f p) (h' : SmoothAt 𝕜 g p) (h0 : g p ≠ 0) :
    SmoothAt 𝕜 (fun q => f q / g q) p := by
  simpa only [div_eq_mul_inv] using h.mul (h'.inv h0)

theorem SmoothAt.real {f : M → ℂ} (h : SmoothAt ℂ f p) : SmoothAt ℝ f p := ContDiffAt.restrict_scalars ℝ h

@[fun_prop] theorem SmoothAt.ofReal {f : M → ℝ} (h : SmoothAt ℝ f p) : SmoothAt ℝ (fun q => (f q : ℂ)) p :=
  h.comp Complex.ofRealCLM.contDiff.contDiffAt

theorem SmoothAt.conj {f : M → ℂ} (h : SmoothAt ℝ f p) : SmoothAt ℝ (fun q => starRingEnd ℂ (f q)) p :=
  h.comp Complex.conjCLE.contDiff.contDiffAt

theorem SmoothAt.norm_sq {f : M → ℂ} (h : SmoothAt ℝ f p) : SmoothAt ℝ (fun q => ‖f q‖ ^ 2) p :=
  ContDiffAt.norm_sq ℝ h

@[fun_prop] theorem SmoothAt.exp {f : M → ℝ} (h : SmoothAt ℝ f p) : SmoothAt ℝ (fun q => Real.exp (f q)) p :=
  ContDiffAt.exp h

@[fun_prop] theorem SmoothAt.log {f : M → ℝ} (h : SmoothAt ℝ f p) (h0 : f p ≠ 0) :
    SmoothAt ℝ (fun q => Real.log (f q)) p := h.comp (Real.contDiffAt_log.2 h0)

theorem IsSection.tsupport_indicator_subset (h : IsSection s U) {G : (Fin d → ℂ) → V}
    (hG : HasCompactSupport G) (hU : tsupport G ⊆ U) :
    tsupport ((s '' U).indicator fun q => G (M.proj q)) ⊆ s '' tsupport G := by
  refine closure_minimal ?_ (hG.image_of_continuousOn (h.continuousOn.mono hU)).isClosed
  rw [support_indicator]
  rintro _ ⟨⟨x, hx, rfl⟩, h0⟩
  exact ⟨x, subset_tsupport _ (by simpa [h.proj_eq x hx] using h0), rfl⟩

theorem IsSection.smoothAt_indicator (h : IsSection s U) {G : (Fin d → ℂ) → V} (hs : ContDiff 𝕜 ∞ G)
    (hG : HasCompactSupport G) (hU : tsupport G ⊆ U) (p : M) :
    SmoothAt 𝕜 ((s '' U).indicator fun q => G (M.proj q)) p := by
  by_cases hp : p ∈ s '' U
  · exact (smoothAt_proj.comp hs.contDiffAt).congr
      (eventually_of_mem (h.isOpen_image.mem_nhds hp) fun q hq => indicator_of_mem hq _)
  · exact (smoothAt_const 0).congr (notMem_tsupport_iff_eventuallyEq.1 fun h' =>
      hp (image_mono hU (h.tsupport_indicator_subset hG hU h')))

end smooth

section diff
variable {V W B I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedField B] [NormedAlgebra ℝ B] {f g : M → V} (ξ : Fin d → ℂ)

def diff (f : M → V) (p : M) : (Fin d → ℂ) →L[ℝ] V := fderiv ℝ (fun x => f (sheet p x)) (M.proj p)

theorem IsSection.diff_eq (h : IsSection s U) (hx : x ∈ U) : diff f (s x) = fderiv ℝ (fun y => f (s y)) x := by
  rw [diff, h.proj_eq x hx]
  exact ((h.sheet_eq hx).fun_comp f).fderiv_eq

theorem eventually_diff_sheet (f : M → V) (p : M) :
    (fun x => diff f (sheet p x)) =ᶠ[𝓝 (M.proj p)] fderiv ℝ fun y => f (sheet p y) := by
  obtain ⟨r, hr, h⟩ := exists_isSection_sheet p
  exact eventually_of_mem (ball_mem_nhds _ hr) fun x => h.diff_eq

theorem diff_congr (h : f =ᶠ[𝓝 p] g) : diff f p = diff g p := (h.comp_tendsto (tendsto_sheet p)).fderiv_eq

theorem SmoothAt.hasFDerivAt (h : SmoothAt ℝ f p) :
    HasFDerivAt (fun x => f (sheet p x)) (diff f p) (M.proj p) := (h.differentiableAt (by simp)).hasFDerivAt

theorem SmoothAt.diff_apply (h : SmoothAt ℝ f p) : SmoothAt ℝ (diff f · ξ) p :=
  ((h.fderiv_right (m := ∞) le_rfl).congr_of_eventuallyEq (eventually_diff_sheet f p)).clm_apply contDiffAt_const

@[simp] theorem diff_const (c : V) : diff (fun _ => c) p = 0 := by simp [diff]

@[simp] theorem diff_proj : diff M.proj p = .id ℝ _ :=
  (EventuallyEq.fderiv_eq (eventually_proj_sheet p)).trans fderiv_id

theorem diff_add (h : SmoothAt ℝ f p) (h' : SmoothAt ℝ g p) :
    diff (fun q => f q + g q) p ξ = diff f p ξ + diff g p ξ :=
  congr($((h.hasFDerivAt.add h'.hasFDerivAt).fderiv) ξ)

theorem diff_sub (h : SmoothAt ℝ f p) (h' : SmoothAt ℝ g p) :
    diff (fun q => f q - g q) p ξ = diff f p ξ - diff g p ξ :=
  congr($((h.hasFDerivAt.sub h'.hasFDerivAt).fderiv) ξ)

theorem diff_sum {S : Finset I} {f : I → M → V} (h : ∀ i ∈ S, SmoothAt ℝ (f i) p) :
    diff (fun q => ∑ i ∈ S, f i q) p ξ = ∑ i ∈ S, diff (f i) p ξ := by
  rw [diff, (HasFDerivAt.fun_sum fun i hi => (h i hi).hasFDerivAt).fderiv]
  simp

theorem diff_mul {f g : M → B} (h : SmoothAt ℝ f p) (h' : SmoothAt ℝ g p) :
    diff (fun q => f q * g q) p ξ = f p * diff g p ξ + g p * diff f p ξ := by
  rw [diff, (h.hasFDerivAt.fun_mul h'.hasFDerivAt).fderiv]
  simp

theorem diff_comp {G : V → W} {G' : V →L[ℝ] W} (h : SmoothAt ℝ f p) (hG : HasFDerivAt G G' (f p)) :
    diff (fun q => G (f q)) p ξ = G' (diff f p ξ) :=
  congr($((HasFDerivAt.comp (g := G) (g' := G') _ (by simpa) h.hasFDerivAt).fderiv) ξ)

theorem diff_comp_real {f : M → ℝ} {G : ℝ → ℝ} {G' : ℝ} (h : SmoothAt ℝ f p) (hG : HasDerivAt G G' (f p)) :
    diff (fun q => G (f q)) p ξ = G' * diff f p ξ := by
  simp [diff_comp ξ h hG.hasFDerivAt, mul_comm]

theorem SmoothAt.diff_smul {f : M → ℂ} (h : SmoothAt ℂ f p) (c : ℂ) : diff f p (c • ξ) = c * diff f p ξ := by
  simp [diff, (h.differentiableAt (by simp)).fderiv_restrictScalars ℝ]

end diff

open Complex in
def delBar (f : M → ℂ) (p : M) (ξ : Fin d → ℂ) : ℂ := (diff f p ξ + I * diff f p (I • ξ)) / 2

open Complex in
def levi (φ : M → ℝ) (p : M) (ξ : Fin d → ℂ) : ℝ :=
  (diff (diff φ · ξ) p ξ + diff (diff φ · (I • ξ)) p (I • ξ)) / 4

structure SmoothPshAt (φ : M → ℝ) (p : M) : Prop where
  smoothAt : SmoothAt ℝ φ p
  nonneg : ∀ ξ, 0 ≤ levi φ p ξ

def RiemannDomain.IsPseudoconvex (M : RiemannDomain d) : Prop :=
  ∃ ρ : M → ℝ, (∀ p, 0 ≤ ρ p ∧ SmoothPshAt ρ p) ∧ ∀ c, IsCompact {p | ρ p ≤ c}

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
