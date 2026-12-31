import Gln.AnabelianGeometry.TeichmullerForms.Hecke.AbelPrym.Affine
import Gln.AnabelianGeometry.TeichmullerForms.Prym.AbelMaps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.AbelPrym
open Filter Topology Rigidity Prym RiemannSurface Siegel Matrix Metric ComplexConjugate

variable {F ι ι' : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] [Fintype ι] [Fintype ι'] {x f : F}
  {v : ι → F} {τ : Matrix ι ι ℂ} {φ : Place ℂ F → ι → ℂ} {p : ℂ → Place ℂ F} {u : ℂ} {P : Place ℂ F}

def velocity (p : ℂ → Place ℂ F) (u : ℂ) : ℂ := deriv (fun w => (p w).eval (uniformizer (p u))) u

def pullback (x : F) (v : ι → F) (p : ℂ → Place ℂ F) (u : ℂ) : ι → ℂ :=
  velocity p u • fun l => form x (v l) (p u)

theorem IsHolomorphicAt.continuousAt (h : IsHolomorphicAt p u) : ContinuousAt p u :=
  RiemannSurface.tendsto_nhds_iff.2 fun f hf => (h f hf).continuousAt

theorem IsHolomorphicAt.deriv_eval (h : IsHolomorphicAt p u) (hf : f ∈ (p u).ring) :
    deriv (fun w => (p w).eval f) u = form f 1 (p u) * velocity p u := by
  rw [form, one_mul]
  exact (hasDerivAt_eval (c := 0) h.continuousAt (by simp [ord_uniformizer])
    (h _ (uniformizer_mem _)).differentiableAt.hasDerivAt hf).deriv

theorem IsHolomorphicAt.exists_lift (h : IsHolomorphicAt p u) (hφ : IsAbelMap x v τ φ) :
    ∃ g, AnalyticAt ℂ g u ∧ deriv g u = pullback x v p u ∧ ∀ᶠ w in 𝓝 u, φ (p w) - g w ∈ (periodVector τ).range := by
  obtain ⟨g, h₁, h₂, h₃⟩ := hφ (p u)
  have a := h _ (uniformizer_mem _)
  exact ⟨_, h₁.comp_of_eq a (by simp), ((h₁.differentiableAt.hasDerivAt.congr_deriv h₂).scomp_of_eq u
    a.differentiableAt.hasDerivAt (by simp)).deriv, h.continuousAt.eventually h₃⟩

theorem exists_local_primitive (h : ∀ᶠ w in 𝓝 u, IsHolomorphicAt p w) (hφ : IsAbelMap x v τ φ)
    (hτ : τ ∈ upperHalfSpace ι) : AnalyticAt ℂ (pullback x v p) u ∧
      ∃ g, ∀ᶠ w in 𝓝 u, HasDerivAt g (pullback x v p w) w ∧ φ (p w) - g w ∈ (periodVector τ).range := by
  classical
  obtain ⟨g, h₁, -, h₂⟩ := h.self_of_nhds.exists_lift hφ
  suffices e : ∀ᶠ w in 𝓝 u, HasDerivAt g (pullback x v p w) w from
    ⟨h₁.deriv.congr (e.mono fun _ h => h.deriv), g, e.and h₂⟩
  filter_upwards [h, h₁.eventually_analyticAt, h₂.eventually_nhds] with w h h₁ h₂
  obtain ⟨g', h₁', e, h₂'⟩ := h.exists_lift hφ
  have hm : ∀ᶠ s in 𝓝 w, g s - g' s ∈ (periodVector τ).range :=
    (h₂'.and h₂).mono fun s h => by simpa only [sub_sub_sub_cancel_left] using sub_mem h.1 h.2
  obtain ⟨U, hU, hU'⟩ := nhds_inter_eq_singleton_of_mem_discrete (s := ((periodVector τ).range : Set (ι → ℂ)))
    ⟨discreteTopology_range_periodVector hτ⟩ hm.self_of_nhds
  refine ((h₁'.differentiableAt.hasDerivAt.congr_deriv e).add_const (g w - g' w)).congr_of_eventuallyEq ?_
  filter_upwards [hm, (h₁.sub h₁').continuousAt.eventually hU] with s a b
  exact eq_add_of_sub_eq' (hU'.le ⟨b, a⟩)

theorem sub_primitive_mem (hφ : IsAbelMap x v τ φ) (hτ : τ ∈ upperHalfSpace ι) {r : ℝ} {Z : ℂ → ι → ℂ}
    (h : ∀ w ∈ ball 0 r, IsHolomorphicAt p w ∧ HasDerivAt Z (pullback x v p w) w) (hu : u ∈ ball 0 r) :
    φ (p u) - Z u - (φ (p 0) - Z 0) ∈ (periodVector τ).range := by
  refine (convex_ball (0 : ℂ) r).isPreconnected.induction₂
    (fun a b => φ (p b) - Z b - (φ (p a) - Z a) ∈ (periodVector τ).range) (fun a ha => ?_)
    (fun a b c _ _ _ h h' => by simpa only [sub_add_sub_cancel] using add_mem h' h)
    (fun a b _ _ => sub_mem_comm_iff.1) (mem_ball_self (pos_of_mem_ball hu)) hu
  replace h := (isOpen_ball.eventually_mem ha).mono h
  obtain ⟨-, g, hg⟩ := exists_local_primitive (h.mono fun _ => And.left) hφ hτ
  obtain ⟨ε, hε, h⟩ := eventually_nhds_iff_ball.1 (h.and hg)
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds a hε)] with b hb
  have d (w hw) := (h w hw).2.1.fun_sub (h w hw).1.2
  have e : g b - Z b = g a - Z a := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun w hw => (d w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (d w hw).deriv.trans (sub_self _)) hb (mem_ball_self hε)
  convert sub_mem (h b hb).2.2 (h a (mem_ball_self hε)).2.2 using 1
  linear_combination e

theorem exists_expansion (hf : f ∈ P.ring) :
    ∃ g, AnalyticAt ℂ g 0 ∧ deriv g 0 = form f 1 P ∧ ∀ᶠ Q in 𝓝 P, Q.eval f = g (Q.eval (uniformizer P)) := by
  refine ⟨fun z => Place.eval ((surface F).loc P z) f, ?_, by simpa using deriv_eval_loc hf, ?_⟩
  · simpa using analyticAt_eval (f := f) ((surface F).param_loc P) ((surface F).pt_mem P) (by simpa)
  filter_upwards [(chartAt ℂ P).eventually_left_inverse (mem_chart_source ℂ P)] with Q e
  rw [← chartAt_apply P Q]
  exact congrArg (·.eval f) e.symm

omit [Fintype ι] in
theorem eval_sum {s : Finset ι} (h : ∀ l, v l ∈ P.ring) : P.eval (∑ l ∈ s, v l) = ∑ l ∈ s, P.eval (v l) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons l s _ ih => rw [Finset.sum_cons, Finset.sum_cons, eval_add (h l) (sum_mem fun l _ => h l), ih]

theorem form_sum (hv : ∀ l, v l ∈ sections (canonicalDivisor ℂ x)) (a : ι → ℂ) (P : Place ℂ F) :
    form x (∑ l, a l • v l) P = a ⬝ᵥ fun l => form x (v l) P := by
  rw [form, Finset.sum_mul, eval_sum fun l => mul_derivative_mem (Submodule.smul_mem _ _ (hv l)) P]
  simp [eval_smul, form, dotProduct]

section group
variable {G : Type} [Group G] [MulSemiringAction G F] [SMulCommClass G ℂ F] {Λ : Subgroup G} {c c' : ℕ}

theorem smul_eval (γ : G) (P : Place ℂ F) (f : F) : (γ • P).eval f = P.eval (γ⁻¹ • f) :=
  eval_comap (MulSemiringAction.toAlgHom ℂ F γ⁻¹) P f

theorem sum_orbit_sub_mem [Fintype G] (hΛ : Λ ≠ ⊤) (hv : IsPrymBasis Λ c x v τ) (hφ : IsAbelMap x v τ φ)
    (P Q : Place ℂ F) : ∑ γ : G, φ (γ • Q) - ∑ γ : G, φ (γ • P) ∈ (periodVector τ).range := by
  have trace (l) : ∑ γ : G, γ⁻¹ • v l = 0 := by
    obtain ⟨σ, hσ⟩ := not_forall.1 (mt Λ.eq_top_iff'.2 hΛ)
    have h := congrArg (∑ γ : G, γ • ·)
      ((mem_prymPart Λ).1 (hv.span_eq.le (Submodule.subset_span ⟨l, rfl⟩)).2 σ hσ)
    have e (δ : G) : ∑ γ : G, (γ * δ) • v l = ∑ γ : G, γ⁻¹ • v l :=
      Fintype.sum_equiv ((Equiv.mulRight δ).trans (.inv G)) _ _ (by simp)
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
    simp only [Finset.smul_sum, smul_smul] at h
    rw [Finset.sum_comm] at h
    simpa [e] using h
  suffices h : IsAbelMap x 0 τ fun P => ∑ γ : G, φ (γ • P) by
    simpa only [sub_self, sub_zero] using h.sub_mem (φ' := fun _ => 0)
      (fun P => ⟨fun _ => 0, analyticAt_const, by ext; simp [form], by simp only [sub_self, zero_mem]; simp⟩) hv.mem P Q
  intro P
  have hπ (γ : G) : γ⁻¹ • uniformizer (γ • P) ∈ P.ring := uniformizer_mem (γ • P)
  choose f hf hf' ef using fun γ : G => hφ (γ • P)
  choose g hg hg' eg using fun γ => exists_expansion (hπ γ)
  have h₀ (γ) : g γ 0 = 0 := by simpa [← smul_eval] using (eg γ).self_of_nhds.symm
  refine ⟨fun u => ∑ γ, f γ (g γ u), Finset.analyticAt_fun_sum _ fun γ _ => (hf γ).comp_of_eq (hg γ) (h₀ γ), ?_, ?_⟩
  · refine (HasDerivAt.fun_sum fun γ _ => (hf γ).differentiableAt.hasDerivAt.scomp_of_eq 0
      (hg γ).differentiableAt.hasDerivAt (h₀ γ).symm).deriv.trans (funext fun l => ?_)
    have m₁ (γ) := P.derivative_mem (ord_uniformizer P) (hπ γ)
    have m₂ (γ : G) : γ⁻¹ • (v l * derivative ℂ (uniformizer (γ • P)) x) ∈ P.ring :=
      mul_derivative_mem (hv.holomorphic l) (γ • P)
    simp only [Finset.sum_apply, Pi.smul_apply, hf', hg', form, smul_eval, one_mul, smul_eq_mul,
      ← eval_mul (m₁ _) (m₂ _), Pi.zero_apply]
    rw [← eval_sum fun γ => mul_mem (m₁ γ) (m₂ γ), ← trace l, Finset.sum_mul]
    congr 2 with γ
    have e := map_derivative (MulSemiringAction.toAlgHom ℂ F γ⁻¹) (uniformizer (γ • P)) x
    simp only [MulSemiringAction.toAlgHom_apply, hv.invariant] at e
    rw [smul_mul', e, mul_comm, mul_assoc, derivative_mul_derivative
      (P.transcendental_of_ord_ne_zero (by simp [← Place.smul_ord, ord_uniformizer]))]
  have hc (γ : G) : Continuous fun P : Place ℂ F => γ • P := continuous_comap _
  filter_upwards [eventually_all.2 eg, eventually_all.2 fun γ => ((hc γ).tendsto P).eventually (ef γ)] with Q e h
  rw [← Finset.sum_sub_distrib]
  exact sum_mem fun γ _ => by simpa only [smul_eval, e] using h γ

variable {x' : F} {v' : ι' → F} {τ' : Matrix ι' ι' ℂ}

theorem exists_change_of_basis (hv : IsPrymBasis Λ c x v τ) (hv' : IsPrymBasis Λ c' x' v' τ') :
    ∃ M : Matrix ι ι' ℂ, (∀ P, (fun l => form x (v l) P) = M *ᵥ fun l => form x' (v' l) P) ∧
      (∀ y, (c' : ℂ) • M *ᵥ periodVector τ' y ∈ (periodVector τ).range) ∧
      (c : ℂ) • imPart τ = (c' : ℂ) • (M * imPart τ' * Mᴴ) := by
  classical
  obtain ⟨w, hw, e⟩ : ∃ w, IsPrymBasis Λ c' x w τ' ∧ ∀ l, form x (w l) = form x' (v' l) :=
    ⟨_, hv'.mul_derivative hv.transcendental hv.invariant, fun l => form_mul_derivative hv.transcendental _ _⟩
  choose M hM using fun l => (Submodule.mem_span_range_iff_exists_fun ℂ).1
    ((hv.span_eq.trans hw.span_eq.symm).le (Submodule.subset_span ⟨l, rfl⟩))
  have h (l P) : form x (v l) P = M l ⬝ᵥ fun l => form x (w l) P := by rw [← hM, form_sum hw.holomorphic]
  refine ⟨.of M, fun P => by simp only [h, e]; rfl, fun y => ?_, ?_⟩
  · apply (exists_isAbelMap_iff hv.mem hv.holomorphic).1 hv.exists_abelMap
    rw [← funext hM, ← mulVec_smul]
    exact (periodGroup_sum_smul hw.holomorphic (.of M)).ge ⟨_, hw.toIsNormalised.smul_mem_periodGroup y, rfl⟩
  obtain ⟨L, m, hm⟩ := exists_isJacobian (surface F)
  obtain ⟨a, ha, -, ea⟩ := (hm.isNormalised_iff hv.transcendental hv.holomorphic).1 hv.toIsNormalised
  obtain ⟨b, hb, -, eb⟩ := (hm.isNormalised_iff hw.transcendental hw.holomorphic).1 hw.toIsNormalised
  have hf (w P) : m.curve.form w P = inner ℂ w (m.curve.vel P) := rfl
  have e (l) : a (imPart τ l) = ∑ k, conj (M l k) • b (imPart τ' k) := hm.form_injective <| funext fun P => by
    rw [ea, h l P, hf, sum_inner]
    exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_left, ← hf, eb, Complex.conj_conj]
  ext i j
  refine ((isPolarised_iff_gram hv.mem).1 ha i j).symm.trans ?_
  simp only [e, sum_inner, inner_sum, inner_smul_left, inner_smul_right, (isPolarised_iff_gram hw.mem).1 hb]
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp [imPart]
  ring

end group

theorem isAbelMap_mulVec {x' : F} {v' : ι' → F} {τ' : Matrix ι' ι' ℂ} (hφ : IsAbelMap x v τ φ) (M : Matrix ι' ι ℂ)
    (hv : ∀ P, (fun l => form x' (v' l) P) = M *ᵥ fun l => form x (v l) P)
    (hM : ∀ y, M *ᵥ periodVector τ y ∈ (periodVector τ').range) : IsAbelMap x' v' τ' fun P => M *ᵥ φ P := by
  intro P
  obtain ⟨f, h₁, h₂, h₃⟩ := hφ P
  let L := M.mulVecLin.toContinuousLinearMap
  refine ⟨fun u => M *ᵥ f u, (L.analyticAt _).comp h₁, ?_, h₃.mono fun Q ⟨y, e⟩ => ?_⟩
  · rw [hv, ← h₂]
    exact (L.hasFDerivAt.comp_hasDerivAt 0 h₁.differentiableAt.hasDerivAt).deriv
  · simpa only [e, mulVec_sub] using hM y

end MainClauses.AnabelianReciprocity.Forms.Hecke.AbelPrym
