import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Ample.SiegelMetric

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
open Filter Topology Asymptotics Transfer.Analytic
open scoped Matrix.Norms.Elementwise ComplexOrder ContDiff

variable {d g g' : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {P : Hecke.PeriodMap X g}
  {P' : Hecke.PeriodMap X' g'} {M : RiemannDomain d} {q : M → X} {q' : M → X'} {p : M} {x : X}
  {τ : X → Matrix (Fin g) (Fin g) ℂ}

theorem exists_uniform_constant [CompactSpace X] {I : Type*} (b : I → X) {Q : ℝ → I → Prop}
    (hQ : ∀ i c c', c ≤ c' → Q c i → Q c' i) (h : ∀ x, ∃ c, ∀ᶠ i in comap b (𝓝 x), Q c i) :
    ∃ c : ℕ, ∀ i, Q c i := by
  choose c hc using h
  obtain ⟨T, hT⟩ := finite_cover_nhds fun x => eventually_comap.1 (hc x)
  refine ⟨T.sup fun x => ⌈c x⌉₊, fun i => ?_⟩
  obtain ⟨x, hx, hi⟩ := Set.mem_iUnion₂.1 (hT.ge (Set.mem_univ (b i)))
  exact hQ i _ _ (Nat.ceil_le.1 (Finset.le_sup (f := fun x => ⌈c x⌉₊) hx)) (hi i rfl)

theorem isBigO_top_of_compactSpace [CompactSpace X] {I : Type*} (b : I → X) {u v : I → ℝ}
    (h : ∀ x, u =O[comap b (𝓝 x)] v) : u =O[⊤] v :=
  let ⟨c, hc⟩ := exists_uniform_constant b (Q := fun c i => ‖u i‖ ≤ c * ‖v i‖)
    (fun _ _ _ hc h => h.trans (by gcongr)) fun x => (h x).bound
  isBigO_top.2 ⟨c, hc⟩

theorem isTheta_top_of_compactSpace [CompactSpace X] {I : Type*} (b : I → X) {u v : I → ℝ}
    (h : ∀ x, u =Θ[comap b (𝓝 x)] v) : u =Θ[⊤] v :=
  ⟨isBigO_top_of_compactSpace b fun x => (h x).1, isBigO_top_of_compactSpace b fun x => (h x).2⟩

theorem holomorphicAt_entry (h : P.IsBranch x τ) (i j : Fin g) : P.HolomorphicAt (τ · i j) x :=
  ⟨τ, (· i j), h, Hecke.analyticAt_matrix.1 analyticAt_id i j, .rfl⟩

variable (P q) in
structure IsHolomorphicMap : Prop where
  continuous : Continuous q
  smoothAt : ∀ p f, P.HolomorphicAt f (q p) → SmoothAt ℂ (fun p => f (q p)) p

variable (P q p) in
def periodMetric : Matrix (Fin d) (Fin d) ℂ :=
  siegelMetric (fun a => (P.immersion (q p)).choose (q (sheet p a))) (M.proj p)

variable (P q p) in
theorem posSemidef_periodMetric : (periodMetric P q p).PosSemidef :=
  posSemidef_siegelMetric <| by
    rw [sheet_proj]
    exact P.mem_siegel (P.immersion (q p)).choose_spec.1.self_of_nhds

namespace IsHolomorphicMap
variable (hq : IsHolomorphicMap P q)
include hq

theorem tendsto (p : M) : Tendsto (fun a => q (sheet p a)) (𝓝 (M.proj p)) (𝓝 (q p)) :=
  (hq.continuous.tendsto p).comp (tendsto_sheet p)

theorem smoothAt_branch (h : P.IsBranch (q p) τ) : SmoothAt ℂ (fun p => τ (q p)) p :=
  contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => hq.smoothAt p _ (holomorphicAt_entry h i j)

theorem eventually_mem (h : P.IsBranch (q p) τ) :
    ∀ᶠ a in 𝓝 (M.proj p), τ (q (sheet p a)) ∈ Siegel.upperHalfSpace _ :=
  ((hq.tendsto p).eventually h.1).mono fun _ => P.mem_siegel

theorem periodMetric_eq (h : P.IsBranch (q p) τ) :
    periodMetric P q p = siegelMetric (fun a => τ (q (sheet p a))) (M.proj p) := by
  have h' : P.IsBranch (q p) (P.immersion (q p)).choose := (P.immersion (q p)).choose_spec
  obtain ⟨γ, hγ, e⟩ := (P.mem_periods_iff h.mem).1 h'.mem
  have ht := tendsto_id.prodMk_nhds h'.continuousAt.tendsto
  rw [e] at ht
  exact (siegelMetric_congr ((hq.tendsto p).eventually (h'.1.mp (ht.eventually (h.act hγ).eventually_eq)))).trans
    (siegelMetric_act (hq.smoothAt_branch h) (hq.eventually_mem h) γ)

theorem eventually_periodMetric_eq (h : P.IsBranch (q p) τ) :
    ∀ᶠ a in 𝓝 (M.proj p), periodMetric P q (sheet p a) = siegelMetric (fun a => τ (q (sheet p a))) a := by
  obtain ⟨r, hr, hs⟩ := exists_isSection_sheet p
  filter_upwards [Metric.ball_mem_nhds _ hr, (hq.tendsto p).eventually h.eventually] with a ha h
  rw [hq.periodMetric_eq h, hs.proj_eq a ha]
  exact siegelMetric_congr ((hs.sheet_eq ha).fun_comp (τ ∘ q))

theorem smoothAt_periodMetric (p : M) (i j : Fin d) : SmoothAt ℝ (periodMetric P q · i j) p :=
  let ⟨_, h⟩ := P.immersion (q p)
  (contDiffAt_siegelMetric (hq.smoothAt_branch h) (hq.eventually_mem h) i j).congr_of_eventuallyEq <|
    (hq.eventually_periodMetric_eq h).mono fun _ e => congrFun₂ e i j

theorem isNegative (p : M) (ξ : Fin d → ℂ) :
    IsNegative (fun s => periodMetric P q (sheet p (M.proj p + s • ξ))) ξ
      (realForm (periodMetric P q p) ξ ξ ^ 2 / 4) := by
  obtain ⟨τ, h⟩ := P.immersion (q p)
  rw [hq.periodMetric_eq h]
  exact (isNegative_siegelMetric (hq.smoothAt_branch h) (hq.eventually_mem h) ξ).congr
    (.symm ((tendsto_line _ ξ).eventually (hq.eventually_periodMetric_eq h)))

theorem le_levi (hq' : IsHolomorphicMap P' q') (h : ∀ p, (periodMetric P q p + periodMetric P' q' p).det ≠ 0)
    (p : M) : letI φ p := Real.log ‖(periodMetric P q p + periodMetric P' q' p).det‖
    SmoothAt ℝ φ p ∧
      ∀ ξ, realForm (periodMetric P q p) ξ ξ + realForm (periodMetric P' q' p) ξ ξ ≤ 8 * levi φ p ξ := by
  have hs (i j) := (hq.smoothAt_periodMetric p i j).add (hq'.smoothAt_periodMetric p i j)
  have hp (p) := ((posSemidef_periodMetric P q p).add
    (posSemidef_periodMetric P' q' p)).posDef_iff_det_ne_zero.2 (h p)
  have hd : SmoothAt ℝ (fun p => (periodMetric P q p + periodMetric P' q' p).det) p := contDiffAt_det hs
  have hφ := (hd.comp (contDiffAt_norm ℝ (h p))).log (norm_ne_zero_iff.2 (h p))
  refine ⟨hφ, fun ξ => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [realForm, levi]
  have hl := ((hq.isNegative p ξ).add (hq'.isNegative p ξ)).leviAtLeast_log_det hξ
    (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (ContDiffAt.continuousAt (hs i j)).comp_of_eq
      (f := fun s : ℂ => M.proj p + s • ξ) (by fun_prop) (by simp)) (.of_forall fun _ => hp _)
  have h₁ := LeviAtLeast.le_levi (ξ := ξ) (hφ := hφ) hl
  have h₂ := realForm_pos (hp p) hξ
  rw [zero_smul, add_zero, sheet_proj, div_le_iff₀ h₂] at h₁
  rw [realForm_add] at h₁ h₂
  refine le_of_mul_le_mul_right ?_ h₂
  linarith [sq_nonneg (realForm (periodMetric P q p) ξ ξ - realForm (periodMetric P' q' p) ξ ξ)]

end IsHolomorphicMap

variable (P d) in
structure Tangent where
  {domain : RiemannDomain d}
  {map : domain → X}
  isHolomorphicMap : IsHolomorphicMap P map
  point : domain
  direction : Fin d → ℂ

namespace Tangent
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

def base (v : Tangent d P) : X := v.map v.point

def deriv (v : Tangent d P) (f : X → V) : V :=
  fderiv ℂ (fun a => f (v.map (sheet v.point a))) (v.domain.proj v.point) v.direction

def lengthSq (v : Tangent d P) : ℝ := realForm (periodMetric P v.map v.point) v.direction v.direction

theorem lengthSq_nonneg (v : Tangent d P) : 0 ≤ v.lengthSq := realForm_nonneg (posSemidef_periodMetric ..) _

theorem deriv_pi (v : Tangent d P) {n : Type*} [Fintype n] {f : X → n → V}
    (h : SmoothAt ℂ (fun p => f (v.map p)) v.point) (i : n) : v.deriv f i = v.deriv (f · i) := by
  rw [deriv, deriv, fderiv_apply (h.differentiableAt (by simp))]
  rfl

variable {I : Type*} {l : Filter I} {v : I → Tangent d P} (hv : Tendsto (fun i => (v i).base) l (𝓝 x))
include hv

theorem isBigO_deriv [CompleteSpace W] {f : X → W} {u : X → V} {G : V → W} (e : f =ᶠ[𝓝 x] G ∘ u)
    (hG : AnalyticAt ℂ G (u x)) (hc : ContinuousAt u x)
    (hu : ∀ᶠ i in l, SmoothAt ℂ (fun p => u ((v i).map p)) (v i).point) :
    (fun i => (v i).deriv f) =O[l] fun i => (v i).deriv u := by
  refine .of_bound (‖fderiv ℂ G (u x)‖ + 1) ?_
  filter_upwards [hu, hv.eventually e.eventuallyEq_nhds, hv.eventually <| hc.eventually <|
    hG.eventually_analyticAt.and (hG.fderiv.continuousAt.tendsto.norm.eventually_le_const (lt_add_one _))]
    with i hu e ⟨hG, hb⟩
  rw [base, ← sheet_proj (v i).point] at hG hb
  have := (hG.differentiableAt.hasFDerivAt.comp _ (f := fun a => u ((v i).map (sheet (v i).point a)))
    (hu.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      (e.comp_tendsto ((v i).isHolomorphicMap.tendsto _))
  exact (congrArg (‖· (v i).direction‖) this.fderiv).trans_le ((fderiv ℂ G _).le_of_opNorm_le hb _)

theorem isTheta_lengthSq (h : P.IsBranch x τ) :
    (fun i => (v i).lengthSq) =Θ[l] fun i => ‖(v i).deriv τ‖ ^ 2 := by
  refine EventuallyEq.trans_isTheta ((hv.eventually h.eventually).mono fun i h => ?_)
    (isTheta_siegelLengthSq (P.mem_siegel h.mem) (h.continuousAt.tendsto.comp hv) _)
  simp only [lengthSq, (v i).isHolomorphicMap.periodMetric_eq h, realForm_siegelMetric, sheet_proj]
  rfl

theorem isBigO_lengthSq {f : X → ℂ} (hf : P.HolomorphicAt f x) :
    (fun i => ‖(v i).deriv f‖ ^ 2) =O[l] fun i => (v i).lengthSq :=
  let ⟨_, _, h, hG, e⟩ := hf
  ((isBigO_deriv hv e hG h.continuousAt ((hv.eventually h.eventually).mono fun i =>
    (v i).isHolomorphicMap.smoothAt_branch)).norm_norm.pow 2).trans (isTheta_lengthSq hv h).2

theorem lengthSq_isBigO {u : I → ℝ} (hu : ∀ f, P.HolomorphicAt f x → (fun i => (v i).deriv f) =O[l] u) :
    (fun i => (v i).lengthSq) =O[l] fun i => u i ^ 2 := by
  obtain ⟨τ, h : P.IsBranch x τ⟩ := P.immersion x
  have : (fun i => (v i).deriv fun y j k => τ y j k) =O[l] u := by
    refine isBigO_pi.2 fun j => isBigO_pi.2 fun k => EventuallyEq.trans_isBigO
      ((hv.eventually h.eventually).mono fun i h => ?_) (hu _ (holomorphicAt_entry h j k))
    have hs : SmoothAt ℂ (fun p j k => τ ((v i).map p) j k) _ := (v i).isHolomorphicMap.smoothAt_branch h
    exact (congrFun ((v i).deriv_pi hs j) k).trans ((v i).deriv_pi (smoothAt_pi.1 hs j) k)
  exact (isTheta_lengthSq hv h).1.trans (this.norm_left.pow 2)

end Tangent
end MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
