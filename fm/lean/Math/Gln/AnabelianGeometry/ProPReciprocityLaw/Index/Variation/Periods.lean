import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.LevelGroup
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Surfaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Continuation
open Filter Topology Set Matrix Family Specialise
open scoped Matrix.Norms.Elementwise

theorem exists_retraction {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {f : E → F} {x : E} (hf : AnalyticAt ℂ f x)
    (h : ∀ W, HasDerivAt (fun t : ℂ => f (x + t • W)) 0 0 → W = 0) :
    ∃ ρ, AnalyticAt ℂ ρ (f x) ∧ ∀ᶠ y in 𝓝 x, ρ (f y) = y := by
  have d := hf.differentiableAt.hasFDerivAt
  obtain ⟨L, hL⟩ := (fderiv ℂ f x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun W hW => h W (HasDerivAt.congr_deriv (d.hasLineDerivAt W) hW))
  have an := L.toContinuousLinearMap.analyticAt (f x)
  have c := (an.comp hf).contDiffAt (n := ⊤)
  have d' : HasFDerivAt (L.toContinuousLinearMap ∘ f) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) x :=
    (L.toContinuousLinearMap.hasFDerivAt.comp x d).congr_fderiv (ContinuousLinearMap.coe_injective hL)
  exact ⟨_, (c.to_localInverse d' (by simp)).analyticAt.comp_of_eq an rfl,
    (c.hasStrictFDerivAt' d' (by simp)).eventually_left_inverse⟩

variable {g n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {β₀ : Quarter g}

theorem analyticAt_entry (i j : Fin g) : AnalyticAt ℂ (fun Ω : Matrix (Fin g) (Fin g) ℂ => Ω i j) Ω :=
  (entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt Ω

theorem exists_analytic_coord (x : Fin (g + g) → ℝ) (β : Quarter g) : ∃ F : Matrix (Fin g) (Fin g) ℂ → ℂ,
    ∀ Ω, IsPeriodMatrix Ω → coord Ω x β = F Ω ∧ AnalyticAt ℂ F Ω := by
  refine ⟨_, fun Ω h => ⟨congrFun (coord_eq_quarterMatrix h x) β, ?_⟩⟩
  have z (i) : AnalyticAt ℂ (fun Ω => (periods Ω *ᵥ fun i => (x i : ℂ)) i) Ω := by
    simp only [Series.periods_mulVec]
    exact (Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_entry i j).fun_mul analyticAt_const).fun_add
      analyticAt_const
  exact (analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul (z i))).cexp'.fun_mul
    (Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.fun_mul (analyticAt_thetaSeries (Ω := fun Ω => Ω)
      (by simp) h analyticAt_entry (.pi fun i => analyticAt_const.fun_mul (z i)) a))

theorem exists_analytic_period {v} (hv : v β₀ = 1) (h : Ω ∈ periodSet v) :
    ∃ ρ, AnalyticAt ℂ ρ v ∧ ∀ᶠ Ω' in 𝓝 Ω, ∀ v', v' β₀ = 1 → Ω' ∈ periodSet v' → ρ v' = Ω' := by
  choose F e an using exists_analytic_coord (g := g) 0
  change ∀ β Ω, _ → null Ω β = _ at e
  have h0 : F β₀ Ω ≠ 0 := e β₀ Ω h.1 ▸ null_ne_zero_of_mem hv h
  let f (Ω : Matrix (Fin g) (Fin g) ℂ) := (fun β => F β Ω / F β₀ Ω, fun i j => Ω j i - Ω i j)
  have val {Ω v} (hv : v β₀ = 1) (h : Ω ∈ periodSet v) : f Ω = (v, 0) := by
    ext <;> simp [f, ← e _ Ω h.1, null_div_null hv h, hv, h.1.1.apply]
  obtain ⟨ρ, hρ, k⟩ := exists_retraction (f := f) (x := Ω) (.prod (.pi fun β => (an β Ω h.1).div (an β₀ Ω h.1) h0)
    (.pi fun i => .pi fun j => (analyticAt_entry j i).sub (analyticAt_entry i j))) fun W d => by
    have d₁ := hasDerivAt_pi.1 (hasFDerivAt_fst.comp_hasDerivAt _ d)
    have d₂ (i) := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasFDerivAt_snd.comp_hasDerivAt _ d) i)
    have line (i j) := (hasDerivAt_mul_const (x := 0) (W i j)).const_add (Ω i j)
    have hW : W.IsSymm := .ext fun i j => sub_eq_zero.1 (((line j i).sub (line i j)).unique (d₂ i j))
    obtain ⟨c, hc⟩ : ∃ c, HasDerivAt (fun t : ℂ => F β₀ (Ω + t • W)) c 0 :=
      ⟨_, (an β₀ Ω h.1).differentiableAt.hasFDerivAt.hasLineDerivAt W⟩
    refine eq_zero_of_deriv_null (c := c / F β₀ Ω) h.1 hW fun β =>
      (((d₁ β).mul hc).congr_of_eventuallyEq ?_).deriv.trans ?_
    · filter_upwards [MumfordTateTateForms.LG.LevelRing.B.line_near h.1 hW, hc.continuousAt.eventually_ne (y := 0) (by simpa)] with t a b
      exact (e β _ a).trans (div_mul_cancel₀ _ b).symm
    · simp [f, e β Ω h.1, div_mul_comm]
  exact ⟨fun v => ρ (v, 0), hρ.comp_of_eq (analyticAt_id.prod analyticAt_const) (val hv h).symm,
    k.mono fun _ k _ hv h => by rwa [val hv h] at k⟩

variable {Y : Type} [TopologicalSpace Y] {p : Y → ℂ}

theorem isMultivalued_periodSet {v : Y → Quarter g → ℂ} (hp : Continuous p) (hv : IsHolomorphic p v)
    (h1 : ∀ y, v y β₀ = 1) (h : ∀ y, v y ∈ nullCone g) : IsMultivalued p fun y => periodSet (v y) where
  branch y Ω hΩ := by
    obtain ⟨⟨ρ, hρ, k⟩, F, hF, e⟩ := And.intro (exists_analytic_period (h1 y) hΩ) (hv y)
    exact ⟨ρ ∘ F, hρ.comp_of_eq hF e.self_of_nhds.symm,
      (e.prod_nhds k).mono fun q a b => (a.2 _ (h1 _) b).symm.trans (congrArg ρ a.1)⟩
  extend y := by
    obtain ⟨Ω, hΩ, a, e⟩ := h y
    obtain ⟨ρ, hρ, k⟩ := exists_analytic_period (h1 y) ⟨hΩ, a, e⟩
    have near := eventually_exists_period (c := a) hΩ (fun k => by simpa [e, k] using h1 y) k
    rw [← e] at near
    have c := hv.continuous hp
    refine ⟨{u | AnalyticAt ℂ ρ (v u) ∧ ρ (v u) ∈ periodSet (v u)}, ?_, fun u hu Ω' h' => ?_⟩
    · filter_upwards [(c.tendsto y).eventually (hρ.eventually_analyticAt.and near)] with u hu
      obtain ⟨Ω', k, h'⟩ := hu.2 (h u)
      exact ⟨hu.1, (k _ (h1 u) h').symm ▸ h'⟩
    obtain ⟨U, hU, e⟩ := exists_moebius_eq (h1 u) hu.2 h'
    exact ⟨moebius U ∘ ρ ∘ v, fun u hu => ((continuousAt_moebius (moebius_spec hU.1 hu.2.1).2).comp_of_eq
      (hu.1.continuousAt.comp c.continuousAt) rfl).continuousWithinAt, e, fun u hu => moebius_mem_periodSet hU hu.2⟩

variable (v : Fin n → Y → Quarter g → ℂ) (q : Y × (Fin n → Matrix (Fin g) (Fin g) ℂ))
  {γ γ' : Fin n → GL (Fin (g + g)) ℤ} {x : Y × (Fin n → Matrix (Fin g) (Fin g) ℂ)}

def periodSurface : Set (Y × (Fin n → Matrix (Fin g) (Fin g) ℂ)) :=
  surface (fun y => {Ω | ∀ i, Ω i ∈ periodSet (v i y)}) q

def deck (γ : Fin n → GL (Fin (g + g)) ℤ) (x : Y × (Fin n → Matrix (Fin g) (Fin g) ℂ)) :
    Y × (Fin n → Matrix (Fin g) (Fin g) ℂ) := (x.1, fun i => moebius (γ i) (x.2 i))

omit [TopologicalSpace Y] in
theorem deck_one : deck 1 x = x := Prod.ext rfl (funext fun _ => moebius_one)

variable {v q}

theorem mem_periodSet (hx : x ∈ periodSurface v q) (i) : x.2 i ∈ periodSet (v i x.1) := snd_mem ⟨x, hx⟩ i

theorem deck_mul (h : ∀ i, γ i ∈ levelGroup g) (h' : ∀ i, γ' i ∈ levelGroup g) (hx : x ∈ periodSurface v q) :
    deck (γ * γ') x = deck γ (deck γ' x) :=
  Prod.ext rfl (funext fun i => moebius_mul (h i).1 (h' i).1 (mem_periodSet hx i).1)

theorem continuousOn_deck (h : ∀ i, γ i ∈ levelGroup g) : ContinuousOn (deck γ) (periodSurface v q) :=
  fun _ hx => (continuousAt_fst.prodMk (continuousAt_pi.2 fun i =>
    (continuousAt_moebius (moebius_spec (h i).1 (mem_periodSet hx i).1).2).comp_of_eq
      ((continuous_apply i).comp continuous_snd).continuousAt rfl)).continuousWithinAt

theorem mapsTo_deck (h : ∀ i, γ i ∈ levelGroup g) (hx : x ∈ periodSurface v q)
    (hγ : deck γ x ∈ periodSurface v q) : MapsTo (deck γ) (periodSurface v q) (periodSurface v q) :=
  mapsTo_surface isPreconnected_connectedComponentIn (continuousOn_deck h)
    (fun _ hy i => moebius_mem_periodSet (h i) (mem_periodSet hy i)) hx hγ

variable (v q) in
def monodromyGroup : Subgroup (Fin n → GL (Fin (g + g)) ℤ) where
  carrier := {γ | (∀ i, γ i ∈ levelGroup g) ∧ MapsTo (deck γ) (periodSurface v q) (periodSurface v q)}
  one_mem' := ⟨fun _ => one_mem _, fun _ hx => by rwa [deck_one]⟩
  mul_mem' h k := ⟨fun i => mul_mem (h.1 i) (k.1 i), fun _ hx => deck_mul h.1 k.1 hx ▸ h.2 (k.2 hx)⟩
  inv_mem' {γ} h :=
    have k (i) : γ⁻¹ i ∈ levelGroup g := inv_mem (h.1 i)
    ⟨k, fun _ hx => mapsTo_deck k (h.2 hx) (by rwa [← deck_mul k h.1 hx, inv_mul_cancel, deck_one]) hx⟩

instance instMulActionSubtypeForallFinGeneralLinearGroupHAddNatIntMemSubgroupMonodromyGroupElemProdForallMatrixComplexPeriodSurface : MulAction (monodromyGroup v q) (periodSurface v q) where
  smul γ x := ⟨deck γ x, γ.2.2 x.2⟩
  one_smul _ := Subtype.ext deck_one
  mul_smul γ γ' x := Subtype.ext (deck_mul γ.2.1 γ'.2.1 x.2)

theorem exists_smul_eq {β : Fin n → Quarter g} (h1 : ∀ i y, v i y (β i) = 1) {x y : periodSurface v q}
    (h : x.1.1 = y.1.1) : ∃ γ : monodromyGroup v q, γ • x = y := by
  choose γ hγ e using fun i => exists_moebius_eq (h1 i _) (mem_periodSet x.2 i) (h ▸ mem_periodSet y.2 i)
  have e : deck γ x.1 = y := Prod.ext h (funext e)
  exact ⟨⟨γ, hγ, mapsTo_deck hγ x.2 (e ▸ y.2)⟩, Subtype.ext e⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Continuation
