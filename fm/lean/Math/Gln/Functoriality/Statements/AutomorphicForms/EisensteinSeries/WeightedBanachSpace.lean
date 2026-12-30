import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
section
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.WeightedBoundedFunctions
section space
variable (H : Type) [MeasurableSpace H]
def boundedBorelFunctions : Submodule ℂ (lp (fun _ : H => ℂ) ∞) where
  carrier := {f | Measurable (fun x => f x)}
  add_mem' := fun {f g} hf hg => by
    have : (fun x => (f + g) x) = fun x => f x + g x := by funext x; simp
    show Measurable (fun x => (f + g) x)
    rw [this]; exact Measurable.add hf hg
  zero_mem' := by
    have : (fun x => (0 : lp (fun _ : H => ℂ) ∞) x) = fun x => 0 := by funext x; simp
    show Measurable (fun x => (0 : lp (fun _ : H => ℂ) ∞) x)
    rw [this]; exact measurable_const
  smul_mem' := fun c f hf => by
    have : (fun x => (c • f) x) = fun x => c * f x := by funext x; simp
    show Measurable (fun x => (c • f) x)
    rw [this]; exact Measurable.const_mul hf c
theorem isClosed_boundedBorelFunctions : IsClosed (boundedBorelFunctions H : Set (lp (fun _ : H => ℂ) ∞)) := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  refine measurable_of_tendsto_metrizable (f := fun n x => f n x) hf ?_
  rw [tendsto_pi_nhds]
  intro x
  rw [tendsto_iff_norm_sub_tendsto_zero] at hg ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hg
  have := lp.norm_apply_le_norm (p := ∞) (by simp) (f n - g) x
  simpa using this
variable {H}
structure Model (wt : H → ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (em : E →ₗ[ℂ] (H → ℂ)) : Prop where
  inj : Function.Injective em
  mem : ∀ b, InE wt (em b) ‖b‖
  sur : ∀ φ s, 0 ≤ s → InE wt φ s → ∃ b, em b = φ ∧ ‖b‖ ≤ s
  pos : ∀ g, 0 < wt g
def weightedEmbedding (wt : H → ℝ) : boundedBorelFunctions H →ₗ[ℂ] (H → ℂ) where
  toFun b x := (wt x : ℂ) * b.1 x
  map_add' a b := by funext x; simp [mul_add]
  map_smul' c b := by funext x; simp; ring
theorem model (wt : H → ℝ) (hm : Measurable wt) (hp : ∀ g, 0 < wt g) : Model wt (weightedEmbedding wt) where
  pos := hp
  inj := by
    intro a b h
    apply Subtype.ext
    apply lp.ext
    funext x
    have h1 : (wt x : ℂ) * a.1 x = wt x * b.1 x := congrFun h x
    exact mul_left_cancel₀ (by exact_mod_cast (hp x).ne') h1
  mem b := by
    refine ⟨(Complex.measurable_ofReal.comp hm).mul b.2, fun x => ?_⟩
    show ‖(wt x : ℂ) * b.1 x‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp x).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (p := ∞) (by simp) b.1 x) (hp x).le
  sur φ s hs h := by
    have hb : ∀ x, ‖φ x / (wt x : ℂ)‖ ≤ s := fun x => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hp x).le, div_le_iff₀ (hp x)]
      exact h.2 x
    have hl : Memℓp (fun x => φ x / (wt x : ℂ)) ∞ := memℓp_infty ⟨s, by rintro _ ⟨x, rfl⟩; exact hb x⟩
    refine ⟨⟨⟨_, hl⟩, h.1.div (Complex.measurable_ofReal.comp hm)⟩, ?_, ?_⟩
    · funext x
      show (wt x : ℂ) * (φ x / wt x) = φ x
      have : (wt x : ℂ) ≠ 0 := by exact_mod_cast (hp x).ne'
      field_simp
    · exact lp.norm_le_of_forall_le hs hb
end space
section gen
variable {H : Type} [MeasurableSpace H] {wt : H → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {em : E →ₗ[ℂ] (H → ℂ)}
theorem weightedBound_mono₂ (hp : ∀ g, 0 < wt g) {φ : H → ℂ} {s s' : ℝ} (h : InE wt φ s) (hs : s ≤ s') : InE wt φ s' :=
  ⟨h.1, fun g => (h.2 g).trans (mul_le_mul_of_nonneg_right hs (hp g).le)⟩
theorem Model.sur' (M : Model wt em) {φ : H → ℂ} (h : MemWeightedSpace wt φ) : φ ∈ LinearMap.range em := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨b, hb, -⟩ := M.sur φ (max s 0) (le_max_right _ _) (weightedBound_mono₂ M.pos hs (le_max_left _ _))
  exact ⟨b, hb⟩
theorem Model.norm_le (M : Model wt em) {b : E} {s : ℝ} (hs : 0 ≤ s) (h : InE wt (em b) s) : ‖b‖ ≤ s := by
  obtain ⟨b', hb, h'⟩ := M.sur _ s hs h
  rwa [← M.inj hb]
theorem Model.lift (M : Model wt em) {X : Type} [AddCommGroup X] [Module ℂ X] (f : X →ₗ[ℂ] (H → ℂ))
    (h : ∀ w, MemWeightedSpace wt (f w)) : ∃ g : X →ₗ[ℂ] E, ∀ w, em (g w) = f w := by
  refine ⟨(LinearEquiv.ofInjective em M.inj).symm.toLinearMap ∘ₗ f.codRestrict _ fun w => M.sur' (h w), fun w => ?_⟩
  have := (LinearEquiv.ofInjective em M.inj).apply_symm_apply (f.codRestrict _ (fun w => M.sur' (h w)) w)
  exact congrArg Subtype.val this
theorem Model.liftOp (M : Model wt em) {L : (H → ℂ) → H → ℂ} {ε : ℝ} (h : IsWeightedOperator wt Set.univ L ε) :
    ∃ T : E →L[ℂ] E, (∀ b, em (T b) = L (em b)) ∧ ‖T‖ ≤ ε := by
  have hI : ∀ b, InE wt (L (em b)) (ε * ‖b‖) := fun b =>
    ⟨h.meas _ ⟨_, M.mem b⟩, fun y => h.bd _ _ (M.mem b) y trivial⟩
  let f : E →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun b => L (em b)
      map_add' := fun a b => by
        funext y; rw [map_add]; exact h.add _ _ ⟨_, M.mem a⟩ ⟨_, M.mem b⟩ y trivial
      map_smul' := fun c b => by
        funext y; rw [map_smul]; exact h.smul c _ ⟨_, M.mem b⟩ y trivial }
  obtain ⟨g, hg⟩ := M.lift f fun b => ⟨_, hI b⟩
  have hb : ∀ b, ‖g b‖ ≤ ε * ‖b‖ := fun b =>
    M.norm_le (mul_nonneg h.pos (norm_nonneg _)) (by rw [hg]; exact hI b)
  exact ⟨g.mkContinuous ε hb, hg, LinearMap.mkContinuous_norm_le _ h.pos _⟩
def push {d : ℕ} (em : E →ₗ[ℂ] (H → ℂ)) (ψ : Vec d →L[ℂ] E) : Vec d →ₗ[ℂ] (H → ℂ) := em ∘ₗ (ψ : Vec d →ₗ[ℂ] E)
def postcompPrecomp {d : ℕ} (T : E →L[ℂ] E) : (Vec d →L[ℂ] Vec d) →L[ℂ] (Vec d →L[ℂ] E) →L[ℂ] (Vec d →L[ℂ] E) :=
  (ContinuousLinearMap.compL ℂ (Vec d →L[ℂ] E) (Vec d →L[ℂ] E) (Vec d →L[ℂ] E) (ContinuousLinearMap.compL ℂ (Vec d) E E T)) ∘L
    (ContinuousLinearMap.compL ℂ (Vec d) (Vec d) E).flip
theorem sandwich_apply₂ {d : ℕ} (T : E →L[ℂ] E) (a : Vec d →L[ℂ] Vec d) (ψ : Vec d →L[ℂ] E) : postcompPrecomp T a ψ = T ∘L (ψ ∘L a) := rfl
theorem norm_sandwich_le {d : ℕ} (T : E →L[ℂ] E) (a : Vec d →L[ℂ] Vec d) : ‖postcompPrecomp T a‖ ≤ ‖T‖ * ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
  rw [sandwich_apply₂]
  calc _ ≤ ‖T‖ * ‖ψ ∘L a‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖T‖ * (‖ψ‖ * ‖a‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by ring
theorem Model.ftype (M : Model wt em) {d : ℕ} {S : ℂ → (Vec d →ₗ[ℂ] (H → ℂ)) → Prop} {t₀ : ℂ}
    (h : HasLocalParametrix S wt t₀ Set.univ (1 / 2)) :
    ∃ (T : ℂ → (Vec d →L[ℂ] E) →L[ℂ] (Vec d →L[ℂ] E)) (V : Submodule ℂ (Vec d →L[ℂ] E)), FiniteDimensional ℂ V ∧
      AnalyticAt ℂ T t₀ ∧ ‖T t₀‖ < 1 ∧ ∀ᶠ t in 𝓝 t₀, ∀ ψ, S t (push em ψ) → ψ - T t ψ ∈ V := by
  obtain ⟨k, L, ε, a, l, e, hL, ha, hs, he, hev⟩ := h
  choose T hT hT' using fun i => M.liftOp (hL i)
  have he' : ∀ x, e x ∈ LinearMap.range em := fun x => by
    obtain ⟨hm, b, hb⟩ := he x
    exact M.sur' ⟨b, hm, fun y => hb y trivial⟩
  choose e' hee using he'
  let F : Submodule ℂ E := Submodule.span ℂ (Set.range e')
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range e')
  refine ⟨fun t => ∑ i, postcompPrecomp (T i) (a i t),
    LinearMap.range (ContinuousLinearMap.compL ℂ (Vec d) F E F.subtypeL).toLinearMap, inferInstance, ?_, ?_, ?_⟩
  · exact Finset.analyticAt_fun_sum _ fun i _ => AnalyticAt.comp (g := postcompPrecomp (d := d) (T i)) (f := a i)
      (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := Vec d →L[ℂ] Vec d) (F := (Vec d →L[ℂ] E) →L[ℂ] (Vec d →L[ℂ] E)) (postcompPrecomp (T i)) _) (ha i)
  · refine (norm_sum_le (E := (Vec d →L[ℂ] E) →L[ℂ] (Vec d →L[ℂ] E)) Finset.univ fun i => postcompPrecomp (T i) (a i t₀)).trans_lt (lt_of_le_of_lt (le_trans (Finset.sum_le_sum fun i _ => ?_) hs) (by norm_num : (1 / 2 : ℝ) < 1))
    exact (norm_sandwich_le _ _).trans (mul_le_mul_of_nonneg_right (hT' i) (norm_nonneg _))
  · filter_upwards [hev] with t ht ψ hψ
    have hmem : ∀ w, (ψ - (∑ i, postcompPrecomp (T i) (a i t)) ψ) w ∈ F := fun w => by
      obtain ⟨c, hc⟩ := ht _ hψ (fun w => ⟨_, M.mem _⟩) w
      have : (ψ - (∑ i, postcompPrecomp (T i) (a i t)) ψ) w = ∑ x, c x • e' x := by
        apply M.inj
        funext y
        have := hc y trivial
        simp only [sub_apply, sum_apply, sandwich_apply₂, ContinuousLinearMap.comp_apply,
          map_sub, map_sum, map_smul, hT, hee, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact this
      rw [this]
      exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    exact ⟨ContinuousLinearMap.codRestrict _ F hmem, by ext w; rfl⟩
def MemSolutionClosure {d : ℕ} (em : E →ₗ[ℂ] (H → ℂ)) (S : ℂ → (Vec d →ₗ[ℂ] (H → ℂ)) → Prop) (t : ℂ) (ψ : Vec d →L[ℂ] E) : Prop :=
  ∀ ν : ℂ → (Vec d →L[ℂ] E) →L[ℂ] ℂ, Differentiable ℂ ν → (∀ t' ψ', S t' (push em ψ') → ν t' ψ' = 0) → ν t ψ = 0
theorem MemSolutionClosure.relat {d : ℕ} {S : ℂ → (Vec d →ₗ[ℂ] (H → ℂ)) → Prop} {t : ℂ} {ψ : Vec d →L[ℂ] E} (h : MemSolutionClosure em S t ψ)
    (p q : E →L[ℂ] ℂ) (w : Vec d) (A : ℂ → Vec d →L[ℂ] Vec d) (hA : Differentiable ℂ A)
    (hr : ∀ t' ψ', S t' (push em ψ') → p (ψ' w) = q (ψ' (A t' w))) : p (ψ w) = q (ψ (A t w)) := by
  have := h (fun t => p ∘L ContinuousLinearMap.apply ℂ E w - q ∘L ContinuousLinearMap.apply ℂ E (A t w)) ?_ ?_
  · exact sub_eq_zero.1 this
  · have h1 : Differentiable ℂ fun t => A t w := hA.clm_apply (differentiable_const _)
    have h2 : Differentiable ℂ fun t => (ContinuousLinearMap.apply ℂ E (A t w) : (Vec d →L[ℂ] E) →L[ℂ] E) :=
      Differentiable.comp (G := (Vec d →L[ℂ] E) →L[ℂ] E) (g := (ContinuousLinearMap.apply ℂ E : Vec d →L[ℂ] (Vec d →L[ℂ] E) →L[ℂ] E))
        (ContinuousLinearMap.differentiable _) h1
    have h3 : Differentiable ℂ fun t => (q ∘L ContinuousLinearMap.apply ℂ E (A t w) : (Vec d →L[ℂ] E) →L[ℂ] ℂ) :=
      (differentiable_const q).clm_comp h2
    exact Differentiable.fun_sub (𝕜 := ℂ) (E := ℂ) (F := (Vec d →L[ℂ] E) →L[ℂ] ℂ)
      (f := fun _ => p ∘L ContinuousLinearMap.apply ℂ E w) (g := fun t => q ∘L ContinuousLinearMap.apply ℂ E (A t w))
      (differentiable_const _) h3
  · intro t' ψ' hs
    exact sub_eq_zero.2 (hr t' ψ' hs)
theorem Model.family [CompleteSpace E] (M : Model wt em) (hQ : Q') {d : ℕ} {S : ℂ → (Vec d →ₗ[ℂ] (H → ℂ)) → Prop}
    (hS : ∀ t ψ, MemSolutionClosure em S t ψ → S t (push em ψ)) {R : ℝ} {V : Set ℂ} (hR : 0 < R)
    (hF : ∀ t₀, ‖t₀‖ < R → HasLocalParametrix S wt t₀ Set.univ (1 / 2)) (hV : IsOpen V) (hV' : V.Nonempty) (hVR : V ⊆ Metric.ball 0 R)
    (hs : ∀ t ∈ V, ∃ ψ : Vec d →ₗ[ℂ] (H → ℂ), Function.Injective ψ ∧ S t ψ ∧ ∀ w, MemWeightedSpace wt (ψ w)) :
    ∃ (ψ : ℂ → Vec d →ₗ[ℂ] (H → ℂ)) (B : ℂ → Vec d →ₗ[ℂ] Vec d), Function.Injective (ψ 0) ∧ (∀ t w, MemWeightedSpace wt (ψ t w)) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℂ), ∀ w, InE wt (ψ t w - ψ 0 w) (ε * ‖w‖)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), Function.Bijective (B t) ∧ S t (ψ t ∘ₗ B t) := by
  let ι : Type := {ν : ℂ → (Vec d →L[ℂ] E) →L[ℂ] ℂ // Differentiable ℂ ν ∧ ∀ t' ψ', S t' (push em ψ') → ν t' ψ' = 0}
  have key : ∀ t ψ, (∀ i : ι, i.1 t ψ = 0) → S t (push em ψ) := fun t ψ h => hS t ψ fun ν h1 h2 => h ⟨ν, h1, h2⟩
  obtain ⟨ψ, B, hc, hi, hev⟩ := hQ E (Vec d) ι (fun i => i.1) (Metric.ball 0 R) V Metric.isOpen_ball
    (convex_ball 0 R).isPreconnected (fun i t _ => i.2.1.analyticAt t) (fun t₀ ht₀ => by
      obtain ⟨T, W, h1, h2, h3, h4⟩ := M.ftype (hF t₀ (by simpa using ht₀))
      exact ⟨T, W, h1, h2, h3, h4.mono fun t ht ψ hψ => ht ψ (key t ψ hψ)⟩) hV hV' hVR (fun t ht => by
      obtain ⟨φ, h1, h2, h3⟩ := hs t ht
      obtain ⟨g, hg⟩ := M.lift φ h3
      have e : push em (LinearMap.toContinuousLinearMap g) = φ := LinearMap.ext hg
      refine ⟨LinearMap.toContinuousLinearMap g, fun a b hab => h1 ?_, fun i => i.2.2 t _ (e ▸ h2)⟩
      rw [← hg, ← hg]; exact congrArg em hab) 0 (Metric.mem_ball_self hR)
  refine ⟨fun t => push em (ψ t), fun t => (B t : Vec d →ₗ[ℂ] Vec d), M.inj.comp hi, fun t w => ⟨_, M.mem _⟩, fun ε hε => ?_, ?_⟩
  · filter_upwards [Metric.tendsto_nhds.1 hc ε hε] with t ht w
    have : push em (ψ t) w - push em (ψ 0) w = em ((ψ t - ψ 0) w) := by simp [push]
    rw [this]
    refine weightedBound_mono₂ M.pos (M.mem _) (((ψ t - ψ 0).le_opNorm w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    rw [dist_eq_norm] at ht; exact ht.le
  · exact hev.mono fun t ht => ⟨ht.1, key t _ ht.2⟩
end gen
end IsobaricSumTheory.WeightedBoundedFunctions
end
end
section
open NumberField MeasureTheory Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.WeightedBoundedFunctions
open AutomorphicRepComparison (Fa)
open RankinSelbergTheory (G)
section gen
variable {H : Type} [MeasurableSpace H] {wt : H → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {em : E →ₗ[ℂ] (H → ℂ)}
theorem Model.evalL (M : Model wt em) (g : H) : ∃ p : E →L[ℂ] ℂ, ∀ b, p b = em b g :=
  ⟨((LinearMap.proj g : (H → ℂ) →ₗ[ℂ] ℂ) ∘ₗ em).mkContinuous (wt g) fun b => by
    rw [mul_comm]; exact (M.mem b).2 g, fun _ => rfl⟩
theorem Model.locallyBounded_embedding [TopologicalSpace H] (M : Model wt em) (hc : ∀ Q, IsCompact Q → ∃ C, ∀ g ∈ Q, wt g ≤ C) (b : E) :
    IsBorelLocallyBounded (em b) := by
  refine ⟨(M.mem b).1, fun Q hQ => ?_⟩
  obtain ⟨C, hC⟩ := hc Q hQ
  exact ⟨‖b‖ * C, fun g hg => ((M.mem b).2 g).trans (mul_le_mul_of_nonneg_left (hC g hg) (norm_nonneg _))⟩
end gen
section main
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {wt : G K n → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {em : E →ₗ[ℂ] Fa K n}
theorem exists_continuousLinear_eq_act (hO : OpAlg) (M : Model wt em) (hc : ∀ Q, IsCompact Q → ∃ C, ∀ g ∈ Q, wt g ≤ C) (o : Oper (G K n)) (g : G K n) :
    ∃ p : E →L[ℂ] ℂ, ∀ b, p b = o.act (em b) g := by
  obtain ⟨-, -, h3, h4, -⟩ := hO K n
  obtain ⟨s, hs, hb⟩ := h4 o
  obtain ⟨C, hC⟩ := hc _ (o.cpt.image (continuous_const_mul g))
  let f : E →ₗ[ℂ] ℂ :=
    { toFun := fun b => o.act (em b) g
      map_add' := fun a b => by
        rw [map_add]; exact congrFun ((h3 o _).2.2.2.1 _ (M.locallyBounded_embedding hc a) (M.locallyBounded_embedding hc b)) g
      map_smul' := fun c b => by
        rw [map_smul]; exact congrFun ((h3 o _).2.2.1 c) g }
  refine ⟨f.mkContinuous (s * max C 0) fun b => ?_, fun _ => rfl⟩
  rw [mul_assoc]
  refine hb (em b) g _ (fun x hx => ((M.mem b).2 _).trans ?_) (mul_nonneg (le_max_right _ _) (norm_nonneg _))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
theorem solution_of_closure (hO : OpAlg) (M : Model wt em) (hc : ∀ Q, IsCompact Q → ∃ C, ∀ g ∈ Q, wt g ≤ C) {d : ℕ}
    (sec : ℂ → Vec d →ₗ[ℂ] Fa K n) (c t : ℂ) (ψ : Vec d →L[ℂ] E) (h : MemSolutionClosure em (Sol sec c) t ψ) : Sol sec c t (push em ψ) := by
  choose ev hev using M.evalL
  refine ⟨fun w => M.locallyBounded_embedding hc _, fun w γ g => ?_, fun w τ g => ?_, fun o A hA w => funext fun g => ?_⟩
  · have := h.relat (ev (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * g)) (ev g) w (fun _ => ContinuousLinearMap.id ℂ _) (differentiable_const _)
      fun t' ψ' hs => by rw [hev, hev]; exact hs.inv w γ g
    rw [hev, hev] at this; exact this
  · have := h.relat (ev (aSc τ * g)) (Complex.exp (c * (AutomorphicRepresentationsGL.dK K * n * τ)) • ev g) w (fun _ => ContinuousLinearMap.id ℂ _)
      (differentiable_const _) fun t' ψ' hs => by rw [smul_apply, hev, hev]; exact hs.cen w τ g
    rw [smul_apply, hev, hev] at this; exact this
  · obtain ⟨p, hp⟩ := exists_continuousLinear_eq_act hO M hc o g
    have := h.relat p (ev g) w A hA.1 fun t' ψ' hs => by rw [hp, hev]; exact congrFun (hs.rel o A hA w) g
    rw [hp, hev] at this; exact this
end main
end IsobaricSumTheory.WeightedBoundedFunctions
namespace IsobaricSumTheory
theorem weightedBoundedFunctions_holds : WeightedBoundedFunctions := by
  intro hQ hO K _ _ n d sec c wt R V hm hp hc hR hF hV hV' hVR hs
  have := (WeightedBoundedFunctions.isClosed_boundedBorelFunctions (RankinSelbergTheory.G K n)).completeSpace_coe
  have M := WeightedBoundedFunctions.model wt hm hp
  exact M.family hQ (WeightedBoundedFunctions.solution_of_closure hO M hc sec c) hR hF hV hV' hVR hs
end IsobaricSumTheory
end
end
