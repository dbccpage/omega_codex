import Gln.AnabelianGeometry.TeichmullerForms.Hecke.AbelPrym.Analysis
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.AbelPrym.Curves
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.Sections

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.AbelPrym
open Filter Topology Rigidity Prym RiemannSurface Metric

variable {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CommRing A] [CommRing B] [Algebra A B]
  {X : Type*} [TopologicalSpace X] {F : X → Type} [∀ i, Field (F i)] [∀ i, Algebra ℂ (F i)]
  [∀ i, IsFunctionField ℂ (F i)] (z : X → E) (i₀ : X) (t : E → A →+* ℂ) (ρ : ∀ i, B →+* F i) (ξ : B)
  (𝒮 : Set (∀ i, Place ℂ (F i)))

def values (q : Σ i, Place ℂ (F i)) : X × (B → ℂ) := (q.1, fun b => q.2.eval (ρ q.1 b))

def nhdsPlace (P : Place ℂ (F i₀)) : Filter (Σ i, Place ℂ (F i)) :=
  comap (values ρ) (𝓝 (values ρ ⟨i₀, P⟩)) ⊓ 𝓟 {q | ρ q.1 ξ ∈ q.2.ring}

structure IsAffineFamily : Prop where
  continuous : Continuous z
  analyticAt : ∀ a, AnalyticAt ℂ (t · a) (z i₀)
  model : ∀ i, IsAffineModel (t (z i)) (ρ i) ξ
  section_mem : ∀ s ∈ 𝒮, ∀ᶠ i in 𝓝 i₀, ρ i ξ ∈ (s i).ring
  section_analytic : ∀ s ∈ 𝒮, ∀ b, IsAnalyticIn z i₀ fun i => (s i).eval (ρ i b)
  frequently : ∀ P, ∃ᶠ Q in 𝓝 P, ∃ s ∈ 𝒮, s i₀ = Q

structure IsChart (P : Place ℂ (F i₀)) (y : B) (p : ∀ i, ℂ → Place ℂ (F i)) : Prop where
  centre : P.eval (ρ i₀ y) = 0
  mem : ∀ᶠ q in 𝓝 (i₀, 0), ρ q.1 ξ ∈ (p q.1 q.2).ring
  holomorphic : ∀ᶠ q in 𝓝 (i₀, 0), IsHolomorphicAt (p q.1) q.2
  analytic : ∀ b, IsAnalyticIn (Prod.map z id) (i₀, 0) fun q => (p q.1 q.2).eval (ρ q.1 b)
  right_inv : ∀ᶠ q in 𝓝 (i₀, 0), (p q.1 q.2).eval (ρ q.1 y) = q.2
  left_inv : ∀ᶠ q in nhdsPlace i₀ ρ ξ P, p q.1 (q.2.eval (ρ q.1 y)) = q.2

variable {ι : Type} [Fintype ι] (x : ∀ i, F i) (v : ∀ i, ι → F i) (τ : X → Matrix ι ι ℂ)
  (φ : ∀ i, Place ℂ (F i) → ι → ℂ)

def torusSections : AddSubgroup (X → ι → ℂ) where
  carrier := {g | ∃ f, AnalyticAt ℂ f (z i₀) ∧ ∀ᶠ i in 𝓝 i₀, g i - f (z i) ∈ (periodVector (τ i)).range}
  zero_mem' := ⟨0, analyticAt_const, .of_forall fun _ => sub_mem (zero_mem _) (zero_mem _)⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, a.add a', (h.and h').mono fun _ h => by
    simpa only [Pi.add_apply, add_sub_add_comm] using add_mem h.1 h.2⟩
  neg_mem' := fun ⟨_, a, h⟩ => ⟨_, a.neg, h.mono fun _ h => by simpa only [Pi.neg_apply, neg_sub'] using neg_mem h⟩

structure IsDisc (p : ∀ i, ℂ → Place ℂ (F i)) (Z : E × ℂ → ι → ℂ) : Prop where
  analyticAt : ∀ᶠ w in 𝓝 (z i₀), ∀ u ∈ ball 0 2, AnalyticAt ℂ Z (w, u)
  injOn : ∀ᶠ i in 𝓝 i₀, Set.InjOn (p i) (ball 0 2)
  lift : ∀ᶠ i in 𝓝 i₀, ∀ u ∈ ball 0 2, Z (z i, u) - φ i (p i u) ∈ (periodVector (τ i)).range ∧
    ∃ k : ℂ, k ≠ 0 ∧ deriv (fun u => Z (z i, u)) u = k • fun l => form (x i) (v i l) (p i u)

variable {z i₀ t ρ ξ 𝒮 x v τ φ} {P : Place ℂ (F i₀)} {y : B} {p : ∀ i, ℂ → Place ℂ (F i)}

theorem tendsto_coordinate (hy : P.eval (ρ i₀ y) = 0) :
    Tendsto (fun q => (q.1, q.2.eval (ρ q.1 y))) (nhdsPlace i₀ ρ ξ P) (𝓝 (i₀, 0)) :=
  hy ▸ ((continuous_id.prodMap (continuous_apply y)).tendsto (values ρ ⟨i₀, P⟩)).comp
    (tendsto_inf_left tendsto_comap)

namespace IsAffineFamily
variable (H : IsAffineFamily z i₀ t ρ ξ 𝒮)
include H

theorem eventually_section (hP : ρ i₀ ξ ∈ P.ring) {U : (Σ i, Place ℂ (F i)) → Prop}
    (h : ∀ᶠ q in nhdsPlace i₀ ρ ξ P, U q) :
    ∀ᶠ Q in 𝓝 P, ∀ s ∈ 𝒮, s i₀ = Q → ∀ᶠ i in 𝓝 i₀, ∀ᶠ R in 𝓝 (s i), U ⟨i, R⟩ := by
  have hc {i} {Q : Place ℂ (F i)} (hQ : ρ i ξ ∈ Q.ring) : ContinuousAt (fun R => values ρ ⟨i, R⟩) Q :=
    continuousAt_const.prodMk (continuousAt_pi.2 fun b => continuousAt_eval ((H.model i).mem hQ b))
  filter_upwards [(hc hP).eventually
    (eventually_comap.1 (eventually_inf_principal.1 h)).eventually_nhds.eventually_nhds]
  rintro _ h s hs rfl
  have : ContinuousAt (fun i => values ρ ⟨i, s i⟩) i₀ :=
    continuousAt_id.prodMk (continuousAt_pi.2 fun b => (H.section_analytic s hs b).continuousAt H.continuous)
  filter_upwards [this.eventually h, H.section_mem s hs] with i h hi
  filter_upwards [(hc hi).eventually h, eventually_mem_ring hi] with R h hR using h _ rfl hR

theorem exists_le_nhdsPlace {U : Ultrafilter (Σ i, Place ℂ (F i))} (hU : Tendsto Sigma.fst U.1 (𝓝 i₀))
    (h : ∀ᶠ q in U.1, ρ q.1 ξ ∈ q.2.ring ∧ ‖q.2.eval (ρ q.1 ξ)‖ ≤ 1) :
    ∃ P : Place ℂ (F i₀), ρ i₀ ξ ∈ P.ring ∧ U ≤ nhdsPlace i₀ ρ ξ P := by
  obtain ⟨Φ, hΦ⟩ := Eventually.choice (l := U.1) (r := fun q (φ : B →+* ℂ) => ∀ b, φ b = q.2.eval (ρ q.1 b))
    (h.mono fun q hq => ⟨(H.model q.1).value hq.1, fun _ => rfl⟩)
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds' (U.map (Φ · ξ))
    ((h.and hΦ).mono fun q hq => mem_closedBall_zero_iff.2 (hq.2 ξ ▸ hq.1.2 : ‖Φ q ξ‖ ≤ 1))
  have ha (a) : Tendsto (Φ · (algebraMap A B a)) U (𝓝 (t (z i₀) a)) :=
    (((H.analyticAt a).continuousAt.comp H.continuous.continuousAt).tendsto.comp hU).congr'
      (hΦ.mono fun q hq => by simp [hq, (H.model q.1).map_algebraMap])
  obtain ⟨φ₀, e, hφ₀⟩ := Families.Etale.exists_converges (f := (Polynomial.aeval (R := A) ξ).toRingHom) (Δ := 1)
    (φ := id) (U := U.map Φ) (t := Polynomial.eval₂RingHom (t (z i₀)) c)
    (fun b => ⟨0, RingHom.Finite.to_isIntegral (H.model i₀).finite _⟩) (by simp) fun q => by
      induction q using Polynomial.induction_on' with
      | add _ _ h h' => simpa only [map_add] using h.add h'
      | monomial k a => simpa [Function.comp_def] using (ha a).mul (Tendsto.pow (f := (Φ · ξ)) hc k)
  obtain ⟨P, hP, e⟩ := (H.model i₀).exists_place φ₀ (RingHom.ext fun a => by simpa using congr($e (.C a)))
  refine ⟨P, hP, le_inf (Tendsto.le_comap (hU.prodMk_nhds (tendsto_pi_nhds.2 fun b => ?_)))
    (le_principal_iff.2 (h.mono fun _ => And.left))⟩
  exact (e b).symm ▸ (tendsto_map'_iff.1 (hφ₀ b)).congr' (hΦ.mono fun _ h => h b)

theorem exists_isChart [CompleteSpace E] (hP : ρ i₀ ξ ∈ P.ring) : ∃ y p, IsChart z i₀ ρ ξ P y p := by
  have := (H.model i₀).finiteType
  obtain ⟨y, hy, h⟩ := (H.model i₀).exists_generator hP
  obtain ⟨f, h₁, h₂, h₃⟩ := exists_implicit H.analyticAt ((H.model i₀).value_comp hP) hy h
  obtain ⟨r, hr, h₂⟩ := exists_radius h₂
  replace h₂ := H.continuous.continuousAt.eventually h₂
  have near : ∀ᶠ q in nhdsPlace i₀ ρ ξ P,
      ρ q.1 ξ ∈ q.2.ring ∧ ∀ b, q.2.eval (ρ q.1 b) = f b (z q.1, q.2.eval (ρ q.1 y)) :=
    eventually_inf_principal.2 <|
      ((((H.continuous.prodMap continuous_id).tendsto (values ρ ⟨i₀, P⟩)).eventually h₃).comap (values ρ)).mono
        fun q h hq => ⟨hq, h _ ((H.model q.1).value_comp hq) rfl⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := ((H.frequently P).and_eventually (H.eventually_section hP
    (near.and ((tendsto_coordinate hy).snd_nhds.eventually (ball_mem_nhds 0 hr))))).exists
  let R (i u) (Q : Place ℂ (F i)) := ρ i ξ ∈ Q.ring ∧ Q.eval (ρ i y) = u ∧ ∀ b, Q.eval (ρ i b) = f b (z i, u)
  obtain ⟨p, hp⟩ : ∃ p : ∀ i, ℂ → Place ℂ (F i), ∀ᶠ q : X × ℂ in 𝓝 (i₀, 0), R q.1 q.2 (p q.1 q.2) := by
    refine ⟨fun i u => Classical.epsilon (R i u), eventually_of_radius hr ?_⟩
    filter_upwards [h₂, h s hs rfl] with i h₂ h u hu
    exact Classical.epsilon_spec (p := R i u) ((H.model i).exists_continuation (convex_ball _ _).isPreconnected
      (f := fun b u => f b (z i, u)) (fun b u hu => h₂ u hu b) h.self_of_nhds.1.1 h.self_of_nhds.2
      (h.mono fun _ h => h.1.2) hu)
  refine ⟨y, p, hy, hp.mono fun _ h => h.1, ?_, fun b => ⟨f b, h₁ b, hp.mono fun _ h => h.2.2 b⟩,
    hp.mono fun _ h => h.2.1, ?_⟩
  · refine (eventually_eventually_snd hp).mp (eventually_of_radius hr (h₂.mono fun i h₂ u hu h => ?_))
    exact (H.model i).isHolomorphicAt h.self_of_nhds.1 fun b => (h₂ u hu b).congr (h.mono fun _ h => (h.2.2 b).symm)
  · filter_upwards [near, (tendsto_coordinate hy).eventually hp] with q h h'
    exact (H.model q.1).eq_of_eval_eq h'.1 h.1 fun b => (h'.2.2 b).trans (h.2 b).symm

variable {c : ℕ} (hv : ∀ i, IsNormalised c (x i) (v i) (τ i)) (hφ : ∀ i, IsAbelMap (x i) (v i) (τ i) (φ i))
  (hrat : ∀ l, ∃ a s, ρ i₀ s ≠ 0 ∧ ∀ i, v i l * derivative ℂ (ρ i ξ) (x i) * ρ i s = ρ i a)
include hv hφ hrat

theorem isAnalyticIn_pullback (hp : IsChart z i₀ ρ ξ P y p) (l : ι) :
    IsAnalyticIn (Prod.map z id) (i₀, 0) fun q : X × ℂ => pullback (x q.1) (v q.1) (p q.1) q.2 l := by
  obtain ⟨a, s, hs, e⟩ := hrat l
  refine (hp.analytic s).of_mul H.continuous
    (((hp.analytic a).mul ((hp.analytic ξ).deriv_snd H.continuous)).congr ?_) ?_ ?_
  · filter_upwards [hp.mem, hp.holomorphic] with q hq h
    have : form (ρ q.1 ξ) (ρ q.1 a) (p q.1 q.2) =
        form (x q.1) (v q.1 l) (p q.1 q.2) * (p q.1 q.2).eval (ρ q.1 s) := by
      rw [← e, mul_right_comm, form_mul_derivative (H.model _).transcendental, form, mul_right_comm]
      exact eval_mul (mul_derivative_mem ((hv _).holomorphic l) _) ((H.model _).mem hq s)
    rw [h.deriv_eval hq, ← mul_assoc, ← form_eq_mul hq ((H.model _).mem hq a), this]
    simp only [pullback, Pi.smul_apply, smul_eq_mul]
    ring
  · filter_upwards [nhdsWithin_le_nhds (eventually_eventually_snd hp.right_inv).self_of_nhds, nhdsNE_le_cofinite _
      ((eventually_cofinite.1 (eventually_eval_ne_zero ℂ hs)).image (·.eval (ρ i₀ y))).compl_mem_cofinite]
      with u e h h₀ using h ⟨_, not_not.2 h₀, e⟩
  · filter_upwards [eventually_eventually_snd hp.holomorphic] with q h
    exact differentiableAt_pi.1 (exists_local_primitive (p := p q.1) h (hφ q.1) (hv q.1).mem).1.differentiableAt l

theorem exists_isDisc [CompleteSpace E] (hP : ρ i₀ ξ ∈ P.ring) : ∃ (a : X → ι → ℂ) (p : _) (Z : _),
    IsDisc z i₀ x v τ (fun i Q => φ i Q - a i) p Z ∧ (∀ᶠ q in nhdsPlace i₀ ρ ξ P, q.2 ∈ p q.1 '' closedBall 0 1) ∧
      ∀ᶠ Q in 𝓝 P, ∀ s ∈ 𝒮, s i₀ = Q → (fun i => φ i (s i)) - a ∈ torusSections z i₀ τ := by
  obtain ⟨y, p, hp⟩ := H.exists_isChart hP
  obtain ⟨Z, hZ, h₀, hd⟩ : ∃ Z : E × ℂ → ι → ℂ, AnalyticAt ℂ Z (z i₀, 0) ∧ (∀ w, Z (w, 0) = 0) ∧
      ∀ᶠ q : X × ℂ in 𝓝 (i₀, 0),
        HasDerivAt (fun u => Z (z q.1, u)) (pullback (x q.1) (v q.1) (p q.1) q.2) q.2 := by
    choose g hg e using H.isAnalyticIn_pullback hv hφ hrat hp
    choose Z hZ h₀ hd using fun l => exists_primitive (z₀ := z i₀) (hg l)
    refine ⟨fun q l => Z l q, .pi hZ, fun w => funext (h₀ · w), ?_⟩
    filter_upwards [eventually_all.2 e, ((H.continuous.prodMap continuous_id).tendsto (i₀, 0)).eventually
      (eventually_all.2 hd)] with q e h using hasDerivAt_pi.2 fun l => (h l).congr_deriv (e l).symm
  have lift : ∀ᶠ q in 𝓝 (i₀, 0),
      φ q.1 (p q.1 q.2) - φ q.1 (p q.1 0) - Z (z q.1, q.2) ∈ (periodVector (τ q.1)).range := by
    obtain ⟨r, hr, h⟩ := exists_radius (hp.holomorphic.and hd)
    refine eventually_of_radius hr (h.mono fun i h u hu => ?_)
    rw [sub_right_comm]
    simpa only [h₀, sub_zero] using sub_primitive_mem (p := p i) (Z := fun u => Z (z i, u)) (hφ i) (hv i).mem h hu
  have ne : ∀ᶠ q in 𝓝 (i₀, 0), velocity (p q.1) q.2 ≠ 0 := by
    filter_upwards [hp.mem, hp.holomorphic, eventually_eventually_snd hp.right_inv] with q hq h e
    exact right_ne_zero_of_mul_eq_one ((h.deriv_eval ((H.model _).mem hq y)).symm.trans
      ((hasDerivAt_id _).congr_of_eventuallyEq e).deriv)
  obtain ⟨r, hr, h⟩ := exists_radius (hp.right_inv.and (lift.and (ne.and hd)))
  obtain ⟨r', hr', h'⟩ := exists_radius hZ.eventually_analyticAt
  obtain ⟨ε, hε, hlt⟩ := NormedField.exists_norm_lt ℂ (half_pos (lt_min hr hr'))
  have hm {u : ℂ} (hu : u ∈ ball 0 2) : ε * u ∈ ball 0 r ∧ ε * u ∈ ball 0 r' := by
    simp only [mem_ball_zero_iff, ← lt_min_iff, norm_mul] at hu ⊢
    nlinarith
  have hε₀ := norm_pos_iff.1 hε
  refine ⟨fun i => φ i (p i 0), fun i u => p i (ε * u), fun q => Z (q.1, ε * q.2), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact h'.mono fun w h u hu =>
      (h _ (hm hu).2).comp_of_eq (analyticAt_fst.prod (analyticAt_const.mul analyticAt_snd)) rfl
  · exact h.mono fun i h u hu u' hu' e => mul_left_cancel₀ hε₀
      ((h _ (hm hu).1).1.symm.trans ((congrArg (·.eval (ρ i y)) e).trans (h _ (hm hu').1).1))
  · refine h.mono fun i h u hu => ?_
    obtain ⟨-, h₁, h₂, h₃⟩ := h _ (hm hu).1
    have d := (h₃.scomp u (hasDerivAt_const_mul ε)).deriv
    exact ⟨sub_mem_comm_iff.1 h₁, _, mul_ne_zero hε₀ h₂, d.trans (smul_smul ..)⟩
  · filter_upwards [hp.left_inv, (tendsto_coordinate hp.centre).snd_nhds.eventually_mem (closedBall_mem_nhds 0 hε)]
      with q e h
    exact ⟨q.2.eval (ρ q.1 y) / ε, by simpa [div_le_one hε] using h, by simpa only [mul_div_cancel₀ _ hε₀]⟩
  filter_upwards [H.eventually_section hP (hp.left_inv.and ((tendsto_coordinate hp.centre).eventually
    (lift.and (((H.continuous.prodMap continuous_id).tendsto (i₀, 0)).eventually hZ.eventually_analyticAt))))]
    with Q h s hs e
  replace h := (h s hs e).mono fun _ h => h.self_of_nhds
  obtain ⟨f, hf, e⟩ := H.section_analytic s hs y
  refine ⟨fun w => Z (w, f w), h.self_of_nhds.2.2.comp_of_eq (analyticAt_id.prod hf)
    (Prod.ext rfl e.self_of_nhds.symm), ?_⟩
  filter_upwards [h, e] with i h e
  simpa only [h.1, ← e, Pi.sub_apply] using h.2.1

end IsAffineFamily
end MainClauses.AnabelianReciprocity.Forms.Hecke.AbelPrym
