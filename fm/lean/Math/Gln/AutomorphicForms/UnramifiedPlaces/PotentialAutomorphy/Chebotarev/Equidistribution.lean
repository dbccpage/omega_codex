import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Chebotarev.PeterWeyl

open Filter Topology MeasureTheory Matrix Complex

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.LawC
open LawA LawB

theorem exists_exp {c : ℝ → ℂ} (cc : Continuous c) (n : ∀ t, ‖c t‖ = 1) (m : ∀ s t, c (s + t) = c s * c t) : ∃ s : ℝ, ∀ t : ℝ, c t = exp (s * t * I) := by
  let f : C(ℝ, Circle) := ⟨fun t => ⟨c t, mem_sphere_zero_iff_norm.2 (n t)⟩, cc.subtype_mk _⟩
  have fm s t : f (s + t) = f s * f t := Subtype.ext (m s t)
  have f0 : f 0 = 1 := by simpa using fm 0 0
  obtain ⟨F, ⟨F0, e⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0 (by simp [f0])
  have e' t : Circle.exp (F t) = f t := congrFun e t
  have add s t : F (s + t) = F s + F t :=
    congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t => F (s + t)) (g₂ := fun t => F s + F t) (by fun_prop) (by fun_prop)
      (funext fun t => by simp only [Function.comp, Circle.exp_add, e', fm]) 0 (by simp [F0])) t
  refine ⟨F 1, fun t => ?_⟩
  have := map_real_smul (AddMonoidHom.mk' F add) F.continuous t 1
  simp only [smul_eq_mul, mul_one, AddMonoidHom.mk'_apply] at this
  have h : c t = (Circle.exp (F t) : ℂ) := by rw [e']; rfl
  rw [h, Circle.coe_exp, this]
  congr 1; push_cast; ring

theorem exists_frequency {H : Type} [Group H] [TopologicalSpace H] {d : ℕ} (ρ : URep H d) (d0 : 0 < d) (irr : ∀ M, (∀ g, Commute M (ρ g).val) → ∃ c : ℂ, M = c • 1)
    {real : ℝ → H} (cr : Continuous real) (add : ∀ s t, real (s + t) = real s * real t) (comm : ∀ t z, real t * z = z * real t) :
    ∃ s : ℝ, ∀ t : ℝ, (ρ (real t)).val = exp (s * t * I) • 1 := by
  choose c hc using fun t => irr (ρ (real t)).val fun g => by
    have := congrArg (fun z => (ρ z).val) (comm t g)
    simp only [map_mul, Submonoid.coe_mul] at this
    exact this
  let i : Fin d := ⟨0, d0⟩
  have e t : c t = (ρ (real t)).val i i := by simp [hc]
  obtain ⟨s, hs⟩ := exists_exp (c := c) (funext e ▸ ((cont ρ).comp cr).matrix_elem i i) (fun t => by
    have := congrFun₂ (ρ (real t)).2.2 i i
    rw [hc, star_smul, star_one, Matrix.mul_smul, Matrix.mul_one, smul_smul] at this
    have := congrArg norm this
    simp at this
    nlinarith [norm_nonneg (c t)]) fun s t => by
      rw [e, add, map_mul, Submonoid.coe_mul, hc, hc]; simp [mul_comm]
  exact ⟨s, fun t => by rw [hc, hs]⟩

variable {P : Type}

structure Rules (M : (P → ℂ) → ℂ → Prop) : Prop where
  one : M (fun _ => 1) 1
  add : ∀ φ ψ c d, Bdd φ → Bdd ψ → M φ c → M ψ d → M (φ + ψ) (c + d)
  mul : ∀ φ c a, M φ c → M (fun v => a * φ v) (a * c)
  lim : ∀ φ c, Bdd φ → (∀ ε > (0 : ℝ), ∃ ψ d, (∀ v, ‖φ v - ψ v‖ ≤ ε) ∧ ‖c - d‖ ≤ ε ∧ M ψ d) → M φ c

theorem lim_weights {l : Filter ℝ} {a : ℝ → ℂ} {w : ℝ → P → ℝ} (w0 : ∀ σ v, 0 ≤ w σ v) (sm : ∀ᶠ σ in l, Summable (w σ))
    (one : Tendsto (fun σ => a σ * ∑' v, (1 : ℂ) * (w σ v : ℝ)) l (𝓝 1)) {φ : P → ℂ} {c : ℂ} (b : Bdd φ)
    (h : ∀ ε > (0 : ℝ), ∃ (ψ : P → ℂ) (d : ℂ), (∀ v, ‖φ v - ψ v‖ ≤ ε) ∧ ‖c - d‖ ≤ ε ∧ Tendsto (fun σ => a σ * ∑' v, ψ v * (w σ v : ℝ)) l (𝓝 d)) :
    Tendsto (fun σ => a σ * ∑' v, φ v * (w σ v : ℝ)) l (𝓝 c) := by
  refine Metric.tendsto_nhds.2 fun ε e0 => ?_
  obtain ⟨ψ, d, h1, h2, h3⟩ := h (ε / 4) (by linarith)
  obtain ⟨C, hC⟩ := b
  filter_upwards [sm, Metric.tendsto_nhds.1 h3 (ε / 4) (by linarith), one.norm.eventually (gt_mem_nhds (show ‖(1 : ℂ)‖ < 2 by simp))] with σ s k1 k2
  have bd (f : P → ℂ) (C : ℝ) (h : ∀ v, ‖f v‖ ≤ C) v : ‖f v * (w σ v : ℝ)‖ ≤ C * w σ v := by
    rw [norm_mul, Complex.norm_of_nonneg (w0 σ v)]; exact mul_le_mul_of_nonneg_right (h v) (w0 σ v)
  have s1 := (s.mul_left _).of_norm_bounded (bd φ C hC)
  have s2 := (s.mul_left _).of_norm_bounded (bd _ _ h1)
  have n2 := tsum_of_norm_bounded (s.hasSum.mul_left _) (bd _ _ h1)
  have e : ∑' v, ψ v * (w σ v : ℝ) = ∑' v, φ v * (w σ v : ℝ) - ∑' v, (φ v - ψ v) * (w σ v : ℝ) := by
    rw [← s1.tsum_sub s2]; exact tsum_congr fun v => by ring
  simp only [one_mul, ← ofReal_tsum, norm_mul, Complex.norm_of_nonneg (tsum_nonneg (w0 σ))] at k2
  rw [dist_eq_norm] at k1 ⊢
  have : a σ * ∑' v, φ v * (w σ v : ℝ) - c = (a σ * ∑' v, ψ v * (w σ v : ℝ) - d) + a σ * ∑' v, (φ v - ψ v) * (w σ v : ℝ) - (c - d) := by rw [e]; ring
  rw [this]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) h2)).trans_lt ?_
  rw [norm_mul]
  have := mul_le_mul_of_nonneg_left n2 (norm_nonneg (a σ))
  nlinarith

variable {M : (P → ℂ) → ℂ → Prop}

theorem norm_trace_le {d : ℕ} (U : unitaryGroup (Fin d) ℂ) : ‖U.val.trace‖ ≤ d :=
  (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => entry_norm_bound_of_unitary U.2 i i)

theorem Rules.weyl (R : Rules M) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] (sep : ∀ g h : G, g ≠ h → ∃ (d : ℕ) (σ : URep G d), σ g ≠ σ h) (Fr : P → G)
    (h : ∀ (d : ℕ) (σ : URep G d), 0 < d → (∀ X, (∀ g, Commute X (σ g).val) → ∃ c : ℂ, X = c • 1) → (fun g => (σ g).val.trace) ≠ 1 → M (fun v => (σ (Fr v)).val.trace) 0)
    (F : C(G, ℂ)) (cl : ∀ g h, F (h * g * h⁻¹) = F g) : M (fun v => F (Fr v)) (∫ g, F g ∂μ) := by
  have int {f : G → ℂ} (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have bd {f : G → ℂ} (c : Continuous f) : Bdd fun v => f (Fr v) := ⟨_, fun v => (⟨f, c⟩ : C(G, ℂ)).norm_coe_le_norm (Fr v)⟩
  have sp : ∀ χ ∈ Submodule.span ℂ (Chi G), Continuous χ ∧ M (fun v => χ (Fr v)) (∫ g, χ g ∂μ) := fun χ hχ => by
    induction hχ using Submodule.span_induction with
    | mem χ m =>
      obtain ⟨d, σ, d0, irr, rfl⟩ := m
      refine ⟨(cont σ).matrix_trace, ?_⟩
      by_cases e : (fun g => (σ g).val.trace) = 1
      · have t g : (σ g).val.trace = 1 := congrFun e g
        simp only [t]
        simpa using R.one
      · rw [integral_schur μ σ d0 irr e]; exact h d σ d0 irr e
    | zero => exact ⟨continuous_const, by simpa using R.mul _ _ 0 R.one⟩
    | add f g _ _ a b =>
      refine ⟨a.1.add b.1, ?_⟩
      simp only [Pi.add_apply]
      rw [integral_add (int a.1) (int b.1)]
      exact R.add _ _ _ _ (bd a.1) (bd b.1) a.2 b.2
    | smul c f _ a =>
      refine ⟨a.1.const_smul c, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul]
      exact R.mul _ _ c a.2
  refine R.lim _ _ (bd F.continuous) fun ε e0 => ?_
  obtain ⟨χ, m, near⟩ := peter_weyl μ sep F cl e0
  refine ⟨_, _, fun v => near _, ?_, (sp χ m).2⟩
  rw [← integral_sub (int F.continuous) (int (sp χ m).1)]
  exact (norm_integral_le_of_norm_le_const (C := ε) (.of_forall near)).trans (by simp)

theorem Rules.irreducible (R : Rules M) {H : Type} [Group H] [TopologicalSpace H] {pos : H → ℝ} (cp : Continuous pos) (pm : ∀ g h, pos (g * h) = pos g + pos h)
    {real : ℝ → H} (cr : Continuous real) (add : ∀ s t, real (s + t) = real s * real t) (comm : ∀ t z, real t * z = z * real t) (pr : ∀ t, pos (real t) = t)
    {D : P → Prop} (w ℓ : P → ℝ) (Fr : P → H) (pf : ∀ v, D v → pos (Fr v) = ℓ v)
    (fin : ∀ u : ℝ → ℝ, HasCompactSupport u → ∀ x, {v : {v // D v} | u (ℓ v.1 - x) ≠ 0}.Finite)
    (abel : ∀ φ : P → ℝ, Bdd (fun v => (φ v : ℂ)) → (∀ u : ℝ → ℝ, Continuous u → HasCompactSupport u →
      Tendsto (fun x : ℝ => ∑' v : {v // D v}, w v.1 * φ v.1 * u (ℓ v.1 - x)) atTop (𝓝 0)) → M (fun v => (φ v : ℂ)) 0)
    (cheb : ∀ (d : ℕ) (σ : URep H d), 0 < d → (∀ X, (∀ g, Commute X (σ g).val) → ∃ c : ℂ, X = c • 1) → (∀ t, σ (real t) = 1) → (fun g => (σ g).val.trace) ≠ 1 →
      ∀ u : ℝ → ℂ, Continuous u → HasCompactSupport u →
        Tendsto (fun x : ℝ => (∑' v : {v // D v}, (w v.1 : ℂ) * (σ (Fr v.1)).val.trace * u (ℓ v.1 - x)).re) atTop (𝓝 0))
    (osc : ∀ s : ℝ, s ≠ 0 → M (fun v => exp (s * pos (Fr v) * I)) 0)
    {d : ℕ} (τ : URep H d) (d0 : 0 < d) (irr : ∀ X, (∀ g, Commute X (τ g).val) → ∃ c : ℂ, X = c • 1) (ne : (fun g => (τ g).val.trace) ≠ 1) :
    M (fun v => (τ (Fr v)).val.trace) 0 := by
  obtain ⟨s, fr⟩ := exists_frequency τ d0 irr cr add comm
  obtain ⟨σ, irr', one, e⟩ := exists_untwist τ cp pm pr fr irr
  by_cases triv : (fun g => (σ g).val.trace) = 1
  · have t g : (σ g).val.trace = 1 := congrFun triv g
    simp only [e, t, mul_one] at ne ⊢
    refine osc s ?_
    rintro rfl
    exact ne (funext fun g => by simp)
  have b (a : ℂ) : Bdd fun v => (((a * (τ (Fr v)).val.trace).re : ℝ) : ℂ) := ⟨‖a‖ * d, fun v => by
    rw [norm_real]
    exact (abs_re_le_norm _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_trace_le _) (norm_nonneg _)))⟩
  have part (a : ℂ) : M (fun v => (((a * (τ (Fr v)).val.trace).re : ℝ) : ℂ)) 0 := by
    refine abel _ (b a) fun u cu su => ?_
    refine (window_twist (fun v : {v // D v} => (w v.1 : ℂ)) _ (fun v => ℓ v.1) (cheb d σ d0 irr' one triv) s a (fun y => (u y : ℂ)) (continuous_ofReal.comp cu)
      (su.comp_left ofReal_zero)).congr fun x => ?_
    rw [re_tsum]
    · refine tsum_congr fun v => ?_
      rw [re_mul_ofReal, re_ofReal_mul, e, pf v.1 v.2]
    · refine summable_of_ne_finset_zero (s := (fin u su x).toFinset) fun v hv => ?_
      have : u (ℓ v.1 - x) = 0 := by simpa using hv
      simp [this]
  obtain ⟨C, hC⟩ := b (-I)
  have := R.add _ _ _ _ (b 1) ⟨C, fun v => by rw [norm_mul, norm_I, one_mul]; exact hC v⟩ (part 1) (R.mul _ _ I (part (-I)))
  convert this using 1
  · funext v
    apply Complex.ext <;> simp
  · simp

end UnramifiedPlaces.PotentialAutomorphy.LawC
