import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.HilbertSpaceLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.AbstractSteps

open MeasureTheory Topology Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Classical

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.JacquetLanglandsSteinberg
variable {G Λ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group Λ] [Countable Λ]
  {j : Λ →* G} {m : Measure G} {D : Set G} {h l : G → ℂ}

theorem keeps [m.IsHaarMeasure] {s : G → G} {r : ℕ} (hr : 0 < r) (cs : Continuous s) (hs : s^[r] = id) (inv : (m.map s).IsMulLeftInvariant) :
    MeasurePreserving s m m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have : IsFiniteMeasureOnCompacts (m.map s) := ⟨fun K hK => by
    rw [Measure.map_apply cs.measurable hK.measurableSet]
    refine (measure_mono fun x hx => ?_).trans_lt (hK.image (cs.iterate r)).measure_lt_top
    exact ⟨s x, hx, congrFun hs x⟩⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, m.map s = c • m := ⟨_, Measure.isMulLeftInvariant_eq_smul _ _⟩
  have p : ∀ n, m.map s^[n] = c ^ n • m := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ', ← Measure.map_map cs.measurable (cs.iterate n).measurable, ih, Measure.map_smul, hc, smul_smul, pow_succ]; exact cs.aemeasurable
  obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : G)
  have := congrArg (· K) (p (r + 1))
  simp only [hs, Measure.map_id, Measure.coe_nnreal_smul_apply] at this
  rw [eq_comm, ENNReal.mul_eq_right (Measure.measure_pos_of_mem_nhds m h1).ne' hK.measure_lt_top.ne, ENNReal.coe_eq_one, pow_eq_one_iff_of_nonneg (by simp) hr.ne'] at this
  exact ⟨cs.measurable, by rw [hc, this, one_smul]⟩

theorem invInv [m.IsHaarMeasure] [m.IsMulRightInvariant] : m.IsInvInvariant :=
  ⟨(keeps (r := 2) two_pos continuous_inv (funext inv_inv) (inferInstanceAs m.inv.IsMulLeftInvariant)).2⟩

theorem exists_S [m.IsHaarMeasure] (hD : Exact j D) {τ : Monoid.End G} {n : ℕ} (hn : 0 < n) (hτ : τ ^ n = 1) (cs : Continuous τ) (hj : ∀ δ, ∃ δ', τ (j δ) = j δ') :
    ∃ S : Lp ℂ 2 (m.restrict D) →L[ℂ] Lp ℂ 2 (m.restrict D), ∀ u f, Rep j u f → Rep j (S u) fun x => f (τ x) := by
  have it : (τ : G → G)^[n] = id := by rw [← Monoid.End.coe_pow, hτ]; rfl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have li : ∀ x, (τ : G → G)^[n] (τ x) = x := congrFun it
  have ri : ∀ x, τ ((τ : G → G)^[n] x) = x := fun x => (Function.iterate_succ_apply' ..).symm.trans (congrFun it x)
  have mτ := keeps (m := m) hn cs it (isMulLeftInvariant_map (τ : G →* G).toMulHom cs.measurable fun x => ⟨_, ri x⟩)
  have hk : ∀ k δ, ∃ δ', (τ : G → G)^[k] (j δ) = j δ' := fun k => by
    induction k with
    | zero => exact fun δ => ⟨δ, rfl⟩
    | succ k ih => exact fun δ => by obtain ⟨δ', e⟩ := hj δ; rw [Function.iterate_succ_apply, e]; exact ih δ'
  have hD' : Exact j (τ ⁻¹' D) := ⟨cs.measurable hD.1, fun g => by
    obtain ⟨δ, h1, h2⟩ := hD.2 (τ g)
    obtain ⟨γ, e⟩ := hk n δ
    refine ⟨γ, by simpa [← e, ri] using h1, fun γ' h3 => ?_⟩
    obtain ⟨δ', e'⟩ := hj γ'
    have : j γ' = j γ := by rw [← e, ← h2 δ' (by simpa [e'] using h3), ← e', li]
    exact (hD.2 ((j γ)⁻¹ * (j δ * τ g))).unique (by simpa [this] using h1) (by simpa using h1)⟩
  obtain ⟨r, r1, r2, r3, r4⟩ := hD.retract
  have mp : MeasurePreserving (fun x => r (τ x)) (m.restrict D) (m.restrict D) := by
    have hm : Measurable fun x => r (τ x) := r1.comp cs.measurable
    refine ⟨hm, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA,
      hD.unfold.2.2.1 _ _ hD' (hm hA) fun γ x => by obtain ⟨δ, e⟩ := hj γ; simp [e, r3], ← mτ.measure_preimage (hA.inter hD.1).nullMeasurableSet]
    congr 1
    ext x
    exact and_congr_left fun hx => by simp [r4 _ hx]
  refine ⟨(Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ mp).toContinuousLinearMap, fun u f hf =>
    ⟨hf.1.comp cs.measurable, fun γ g => by obtain ⟨δ, e⟩ := hj γ; simp [e, hf.2.1], ?_⟩⟩
  refine (Lp.coeFn_compMeasurePreserving u mp).trans ((mp.quasiMeasurePreserving.ae hf.2.2).mono fun x hx => ?_)
  obtain ⟨γ, e⟩ := r2 (τ x)
  exact hx.trans (by rw [e, hf.2.1])

theorem kf_eq (hs : Side j m D h) (hl : Side j m D l) (x x' : G) : kf j m h l x x' = ∫ z in D, conj (ker j h z x) * ker j l z x' ∂m := by
  obtain ⟨_, _⟩ := hs.haar
  have := invInv (m := m)
  have c : Continuous (ker j l · x') := hl.ker_cont.comp (.prodMk_left x')
  have ch := hs.cont.1
  have i0 : Integrable (fun g => h g * ker j l (x * g⁻¹) x') m :=
    (ch.mul (c.comp (by fun_prop))).integrable_of_hasCompactSupport hs.cont.2.mul_right
  have i1 : Integrable (fun z => h (z⁻¹ * x) * ker j l z x') m := by simpa using i0.comp_inv.comp_mul_left x⁻¹
  have e : kf j m h l x x' = ∫ z, h (z⁻¹ * x) * ker j l z x' ∂m := by
    rw [kf, ← integral_inv_eq_self, ← integral_mul_left_eq_self _ x⁻¹]; simp
  have fin := i1.2
  rw [HasFiniteIntegral, hs.exact.unfold.1] at fin
  rw [e, hs.exact.unfold.2.1 _ i1, ← integral_tsum (fun γ => by exact Continuous.aestronglyMeasurable ((ch.comp (by fun_prop)).mul (c.comp (continuous_const_mul _)))) fin.ne]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [ker_left, tsum_mul_right]
  congr 1
  rw [JacquetLanglandsSteinberg.ker, Complex.conj_tsum, ← (Equiv.inv Λ).tsum_eq]
  simp

theorem twistedTrace_eq_integral_inner (hs : Side j m D h) (hl : Side j m D l) {K L : G → Lp ℂ 2 (m.restrict D)} {C C' : ℝ} (k2 : ∀ x, ‖K x‖ ≤ C) (l2 : ∀ x, ‖L x‖ ≤ C')
    (k3 : ∀ x, Rep j (K x) (ker j h x)) {s : G → G} (cs : Continuous s) {p : G} (l3 : ∀ z, Rep j (L z) fun x => ker j l z (s x * p)) :
    Integrable (fun x => kf j m h l x (s x * p)) (m.restrict D) ∧ trc j m D s h l p = ∫ z in D, ⟪K z, L z⟫_ℂ ∂m := by
  have : IsFiniteMeasure (m.restrict D) := isFiniteMeasure_restrict.2 hs.fin
  simp only [trc, kf_eq hs hl]
  refine (fubini_L2 K L (w := 1) (Continuous.measurable ?_) (integrable_const _) k2 l2 fun z => ?_).imp_right fun e => e.trans (by simp)
  · exact (Complex.continuous_conj.comp (hs.ker_cont.comp continuous_swap)).mul (hl.ker_cont.comp (f := fun q : G × G => (q.2, s q.1 * p)) (by fun_prop))
  · filter_upwards [(k3 z).2.2, (l3 z).2.2] with x e1 e2
    simp [e1, e2, mul_comm]

theorem exists_R (hs : Side j m D h) {ρ : G →* (Lp ℂ 2 (m.restrict D) →L[ℂ] Lp ℂ 2 (m.restrict D))} (r1 : ∀ y, star (ρ y) = ρ y⁻¹)
    (hρ : ∀ y u f, Rep j u f → Rep j (ρ y u) fun x => f (x * y))
    {K : G → Lp ℂ 2 (m.restrict D)} {C : ℝ} (k1 : Continuous K) (k2 : ∀ x, ‖K x‖ ≤ C) (k3 : ∀ x, Rep j (K x) (ker j h x))
    {E : Lp ℂ 2 (m.restrict D) →L[ℂ] Lp ℂ 2 (m.restrict D)} (sa : ∀ v w, ⟪v, E w⟫_ℂ = ⟪E v, w⟫_ℂ) (hE : ∀ t, h t ≠ 0 → ρ t * E = E * ρ t) :
    ∃ R : Lp ℂ 2 (m.restrict D) → Lp ℂ 2 (m.restrict D), (∀ u, R u =ᵐ[m.restrict D] (⟪K ·, u⟫_ℂ)) ∧ ∀ u, R (E u) = E (R u) := by
  obtain ⟨_, _⟩ := hs.haar
  have : IsFiniteMeasure (m.restrict D) := isFiniteMeasure_restrict.2 hs.fin
  have hm : ∀ u, MemLp (⟪K ·, u⟫_ℂ) 2 (m.restrict D) := fun u =>
    .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (C * ‖u‖) (.of_forall fun x => (norm_inner_le_norm _ _).trans (by gcongr; exact k2 x))
  have key : ∀ u v, ⟪v, (hm u).toLp _⟫_ℂ = ∫ t, h t * ⟪v, ρ t u⟫_ℂ ∂m := fun u v => by
    obtain ⟨f, hf⟩ := hs.exact.rep u
    have m1 := hf.1
    have m2 := hs.cont.1.measurable
    have m3 : Measurable fun x => conj (v x) := Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable v).measurable
    refine .trans ?_ (fubini_L2 (fun _ => v) (ρ · u) (φ := fun x t => h t * f (x * t) * conj (v x)) (C' := ‖u‖) (by unfold Function.uncurry; fun_prop)
      (hs.cont.1.integrable_of_hasCompactSupport hs.cont.2) (fun _ => le_rfl) (fun t => le_of_eq ?_) fun t => (hρ t u f hf).2.2.mono fun x e => by simp [e, mul_assoc]).2
    · rw [L2.inner_def]
      refine integral_congr_ae ((hm u).coeFn_toLp.mono fun x e => ?_)
      simp [e, (hs.pair (k3 x) hf).2, integral_mul_const]
    · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, r1,
        ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, norm_eq_sqrt_re_inner (𝕜 := ℂ) u]
      rfl
  refine ⟨fun u => (hm u).toLp _, fun u => (hm u).coeFn_toLp, fun u => ext_inner_left ℂ fun v => ?_⟩
  rw [sa, key, key]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : h t = 0
  · simp [ht]
  · simp only [← sa, ← mul_apply_eq_comp, hE t ht]

end GeneralLinearForms.TwistedTrace
