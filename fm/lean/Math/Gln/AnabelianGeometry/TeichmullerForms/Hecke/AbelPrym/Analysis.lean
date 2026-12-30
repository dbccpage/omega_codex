import Gln.AnabelianGeometry.TeichmullerForms.Hecke.WeierstrassDivision

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.AbelPrym
open Filter Topology Metric
open scoped ContDiff

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
  {X : Type*} [TopologicalSpace X] {z : X → E} {i₀ : X} {z₀ : E}

def IsAnalyticIn (z : X → E) (i₀ : X) (g : X → V) : Prop :=
  ∃ f, AnalyticAt ℂ f (z i₀) ∧ ∀ᶠ i in 𝓝 i₀, g i = f (z i)

theorem IsAnalyticIn.continuousAt {g : X → V} (h : IsAnalyticIn z i₀ g) (hz : Continuous z) :
    ContinuousAt g i₀ :=
  let ⟨_, hf, e⟩ := h; (hf.continuousAt.comp hz.continuousAt).congr (EventuallyEq.symm e)

theorem IsAnalyticIn.congr {g g' : X → V} (h : IsAnalyticIn z i₀ g) (e : ∀ᶠ i in 𝓝 i₀, g' i = g i) :
    IsAnalyticIn z i₀ g' :=
  let ⟨f, hf, e'⟩ := h; ⟨f, hf, EventuallyEq.trans e e'⟩

theorem IsAnalyticIn.mul {g g' : X → ℂ} (h : IsAnalyticIn z i₀ g) (h' : IsAnalyticIn z i₀ g') :
    IsAnalyticIn z i₀ fun i => g i * g' i :=
  let ⟨_, hf, e⟩ := h; let ⟨_, hf', e'⟩ := h'; ⟨_, hf.mul hf', EventuallyEq.mul e e'⟩

theorem IsAnalyticIn.inv {g : X → ℂ} (h : IsAnalyticIn z i₀ g) (h₀ : g i₀ ≠ 0) :
    IsAnalyticIn z i₀ fun i => (g i)⁻¹ :=
  let ⟨_, hf, e⟩ := h; ⟨_, hf.inv (e.self_of_nhds ▸ h₀), EventuallyEq.inv e⟩

theorem exists_radius {p : X × ℂ → Prop} (h : ∀ᶠ q in 𝓝 (i₀, 0), p q) :
    ∃ r > 0, ∀ᶠ i in 𝓝 i₀, ∀ u ∈ ball (0 : ℂ) r, p (i, u) := by
  obtain ⟨⟨s, r⟩, ⟨hs, hr⟩, h⟩ := ((𝓝 i₀).basis_sets.prod_nhds nhds_basis_ball).eventually_iff.1 h
  exact ⟨r, hr, mem_of_superset hs fun i hi u hu => h ⟨hi, hu⟩⟩

theorem eventually_of_radius {p : X × ℂ → Prop} {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ i in 𝓝 i₀, ∀ u ∈ ball (0 : ℂ) r, p (i, u)) : ∀ᶠ q in 𝓝 (i₀, 0), p q :=
  (h.prod_nhds (ball_mem_nhds (0 : ℂ) hr)).mono fun _ hq => hq.1 _ hq.2

theorem eventually_eventually_snd {p : X × ℂ → Prop} {q₀ : X × ℂ} (h : ∀ᶠ q in 𝓝 q₀, p q) :
    ∀ᶠ q in 𝓝 q₀, ∀ᶠ u in 𝓝 q.2, p (q.1, u) :=
  h.eventually_nhds.mono fun q hq => ((Continuous.prodMk_right q.1).tendsto q.2).eventually hq

theorem IsAnalyticIn.deriv_snd {g : X × ℂ → ℂ} {q₀ : X × ℂ} (h : IsAnalyticIn (Prod.map z id) q₀ g)
    (hz : Continuous z) : IsAnalyticIn (Prod.map z id) q₀ fun q => deriv (fun u => g (q.1, u)) q.2 := by
  obtain ⟨f, hf, e⟩ := h
  refine ⟨_, ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : E × ℂ)).analyticAt _).comp hf.fderiv, ?_⟩
  filter_upwards [eventually_eventually_snd e,
    ((hz.prodMap continuous_id).tendsto q₀).eventually hf.eventually_analyticAt] with q e hq
  exact ((hq.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 (z q.1)).prodMk (hasDerivAt_id q.2))).congr_of_eventuallyEq e).deriv

theorem exists_substitution {g : E × ℂ → ℂ} (hg : AnalyticAt ℂ g (z₀, 0)) :
    ∃ r > 0, ∀ (K : Type) [TopologicalSpace K] [CompactSpace K], ∃ G : E × C(K, ℂ) → C(K, ℂ),
      ∀ w ∈ ball z₀ r, ∀ c, ‖c‖ < r → AnalyticAt ℂ G (w, c) ∧ ∀ k, G (w, c) k = g (w, c k) := by
  obtain ⟨p, R, h⟩ : AnalyticAt ℂ (fun q => g (q + (z₀, 0))) 0 :=
    hg.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp)
  obtain ⟨r, -, hr, hrR⟩ := ENNReal.lt_iff_exists_real_btwn.1 h.r_pos
  rw [ENNReal.ofReal_pos] at hr
  refine ⟨r, hr, fun K _ _ => ?_⟩
  obtain ⟨G, hG⟩ := Weierstrass.exists_superposition K h
  let L : E × C(K, ℂ) →L[ℂ] C(K, E × ℂ) := (ContinuousLinearMap.const ℂ K ∘L .inl ℂ E ℂ).coprod
    ((ContinuousLinearMap.inr ℂ E ℂ).compLeftContinuous ℂ K)
  have hL (q k) : L q k = (q.1, q.2 k) := by simp [L]
  refine ⟨fun q => G (L (q.1 - z₀, q.2)), fun w hw c hc => ?_⟩
  obtain ⟨h₁, h₂⟩ := hG (L (w - z₀, c)) (by
    refine lt_of_le_of_lt ?_ hrR
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_le _ hr.le).2 fun k => ?_)
    rw [hL]
    exact max_le (mem_ball_iff_norm.1 hw).le ((c.norm_coe_le_norm k).trans hc.le))
  exact ⟨h₁.comp_of_eq ((L.analyticAt _).comp ((analyticAt_fst.sub analyticAt_const).prod analyticAt_snd)) rfl,
    fun k => by simp [h₂, hL]⟩

theorem exists_primitive {g : E × ℂ → ℂ} (hg : AnalyticAt ℂ g (z₀, 0)) :
    ∃ Z : E × ℂ → ℂ, AnalyticAt ℂ Z (z₀, 0) ∧ (∀ w, Z (w, 0) = 0) ∧
      ∀ᶠ q in 𝓝 (z₀, 0), HasDerivAt (fun u => Z (q.1, u)) (g q) q.2 := by
  refine ⟨fun q => q.2 * ∫ s in (0 : ℝ)..1, g (q.1, s • q.2), analyticAt_snd.mul ?_, by simp, ?_⟩
  · obtain ⟨r, hr, h⟩ := exists_substitution hg
    obtain ⟨G, hG⟩ := h unitInterval
    let L : C(unitInterval, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun f => ∫ s in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one s)
        map_add' := fun a b => intervalIntegral.integral_add
          ((a.continuous.comp continuous_projIcc).intervalIntegrable _ _)
          ((b.continuous.comp continuous_projIcc).intervalIntegrable _ _)
        map_smul' := fun a f => by simp }
    have hL (f) : ‖L f‖ ≤ |1 - 0| * ‖f‖ := mul_comm ‖f‖ _ ▸
      intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => f.norm_coe_le_norm _
    let c : C(unitInterval, ℂ) := ⟨fun s => (s : ℝ), by fun_prop⟩
    have hc : AnalyticAt ℂ (fun q : E × ℂ => q.2 • c) (z₀, 0) := analyticAt_snd.smul analyticAt_const
    refine (((L.mkContinuous _ hL).analyticAt _).comp ((hG z₀ (mem_ball_self hr) 0 (by simpa)).1.comp_of_eq
      (analyticAt_fst.prod hc) (by simp))).congr ?_
    filter_upwards [continuousAt_fst.eventually (ball_mem_nhds z₀ hr),
      hc.continuousAt.norm.eventually_lt (continuousAt_const (y := r)) (by simpa)] with q h₁ h₂
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    refine ((hG _ h₁ _ h₂).2 _).trans ?_
    simp [c, Set.projIcc_of_mem _ hs, mul_comm]
  obtain ⟨r, hr, h⟩ := exists_radius hg.eventually_analyticAt
  refine eventually_of_radius hr (h.mono fun w hw u hu => ?_)
  have hd : DifferentiableOn ℂ (fun u => g (w, u)) (ball 0 r) :=
    fun u hu => (hw u hu).curry_right.differentiableWithinAt
  obtain ⟨Φ, hΦ⟩ := hd.isExactOn_ball
  refine ((hΦ u hu).sub_const (Φ 0)).congr_of_eventuallyEq ((isOpen_ball.eventually_mem hu).mono fun v hv => ?_)
  have hm : Set.MapsTo (fun s : ℝ => 0 + s • v) (Set.Icc 0 1) (ball 0 r) := fun s hs =>
    (convex_ball _ _).add_smul_mem (mem_ball_self hr) (by rwa [zero_add]) hs
  simpa using intervalIntegral.integral_unitInterval_deriv_eq_sub (f := Φ) (f' := fun u => g (w, u))
    (z₀ := 0) (z₁ := v) (hd.continuousOn.comp (by fun_prop) hm) fun s hs => hΦ _ (hm hs)

theorem IsAnalyticIn.of_mul {g b : X × ℂ → ℂ} (hz : Continuous z) (hb : IsAnalyticIn (Prod.map z id) (i₀, 0) b)
    (ha : IsAnalyticIn (Prod.map z id) (i₀, 0) fun q => b q * g q) (h₀ : ∀ᶠ u in 𝓝[≠] 0, b (i₀, u) ≠ 0)
    (hg : ∀ᶠ q in 𝓝 (i₀, 0), DifferentiableAt ℂ (fun u => g (q.1, u)) q.2) :
    IsAnalyticIn (Prod.map z id) (i₀, 0) g := by
  obtain ⟨a', ha, ea⟩ := ha
  obtain ⟨b', hb, eb⟩ := hb
  obtain ⟨r₁, h₁, ha⟩ := exists_substitution (z₀ := z i₀) ha
  obtain ⟨r₂, h₂, hb⟩ := exists_substitution (z₀ := z i₀) hb
  obtain ⟨r₃, h₃, h⟩ := exists_radius (ea.and (eb.and (hg.and
    (continuousAt_snd.eventually (eventually_nhdsWithin_iff.1 h₀)))))
  obtain ⟨r, hr, hlt⟩ := exists_between (lt_min h₁ (lt_min h₂ h₃))
  simp only [lt_min_iff] at hlt
  obtain ⟨A, hA⟩ := ha (sphere (0 : ℂ) r)
  obtain ⟨B, hB⟩ := hb (sphere (0 : ℂ) r)
  let c : C(sphere (0 : ℂ) r, ℂ) := ⟨(↑), by fun_prop⟩
  have hc : ‖c‖ ≤ r := (ContinuousMap.norm_le _ hr.le).2 fun k => by simp [c]
  have hk (k) : c k ∈ ball (0 : ℂ) r₃ := sphere_subset_ball hlt.2.2 k.2
  replace hA (w hw) := hA w hw c (hc.trans_lt hlt.1)
  replace hB (w hw) := hB w hw c (hc.trans_lt hlt.2.1)
  have hp : AnalyticAt ℂ (fun q : E × ℂ => (q.1, c)) (z i₀, 0) := analyticAt_fst.prod analyticAt_const
  obtain ⟨I, hI, e⟩ := Weierstrass.exists_inverse (f := fun q : E × ℂ => B (q.1, c) * (c - q.2 • 1))
    (((hB _ (mem_ball_self h₂)).1.comp_of_eq hp rfl).mul
      (analyticAt_const.sub (analyticAt_snd.smul analyticAt_const)))
    ((ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun k => by
      obtain ⟨-, e, -, h⟩ := h.self_of_nhds _ (hk k)
      have : c k ≠ 0 := ne_zero_of_mem_sphere hr.ne' k
      simpa [(hB _ (mem_ball_self h₂)).2, this, e] using h this)
  obtain ⟨L, hL⟩ := Weierstrass.exists_cauchy_functional hr
  refine ⟨fun q => L (A (q.1, c) * I q),
    (L.analyticAt _).comp (((hA _ (mem_ball_self h₁)).1.comp_of_eq hp rfl).mul hI), ?_⟩
  refine (((hz.prodMap continuous_id).tendsto (i₀, 0)).eventually e).mp (eventually_of_radius hr ?_)
  filter_upwards [h, hz.continuousAt.eventually (ball_mem_nhds (z i₀) h₁),
    hz.continuousAt.eventually (ball_mem_nhds (z i₀) h₂)] with i h m₁ m₂ u hu e
  refine (hL (fun u => g (i, u))
    (fun v hv => (h v (closedBall_subset_ball hlt.2.2 hv)).2.2.1.differentiableWithinAt) u hu _ fun k => ?_).symm
  have e : I (z i, u) k * (B (z i, c) k * (c k - u * 1)) = 1 := congr($e k)
  change A (z i, c) k * I (z i, u) k * (c k - u) = g (i, c k)
  rw [((hB _ m₂).2 k).trans (h _ (hk k)).2.1.symm] at e
  rw [((hA _ m₁).2 k).trans (h _ (hk k)).1.symm]
  linear_combination g (i, c k) * e

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {t : E → A →+* ℂ}

theorem analyticAt_eval₂ (ht : ∀ a, AnalyticAt ℂ (t · a) z₀) {r : ℕ} {v : E → Fin r → ℂ}
    (hv : AnalyticAt ℂ v z₀) (q : MvPolynomial (Fin r) A) :
    AnalyticAt ℂ (fun w => q.eval₂ (t w) (v w)) z₀ :=
  Finset.analyticAt_fun_sum _ fun _ _ => (ht _).mul
    (Finset.analyticAt_fun_prod _ fun k _ => (analyticAt_pi_iff.1 hv k).pow _)

theorem exists_implicit [CompleteSpace E] [Algebra.FiniteType A B] (ht : ∀ a, AnalyticAt ℂ (t · a) z₀)
    {φ₀ : B →+* ℂ} (h₀ : φ₀.comp (algebraMap A B) = t z₀) {y : B} (hy : φ₀ y = 0)
    (h : ∀ b, ∃ c s a, φ₀ s ≠ 0 ∧
      s * (b - algebraMap A B c) - a * y ∈ (RingHom.ker (t z₀)).map (algebraMap A B)) :
    ∃ f : B → E × ℂ → ℂ, (∀ b, AnalyticAt ℂ (f b) (z₀, 0)) ∧
      (∀ᶠ q in 𝓝 (z₀, 0), ∀ b, AnalyticAt ℂ (fun u => f b (q.1, u)) q.2) ∧
      ∀ᶠ q : E × (B → ℂ) in 𝓝 (z₀, φ₀), ∀ φ : B →+* ℂ, φ.comp (algebraMap A B) = t q.1 → ⇑φ = q.2 →
        ∀ b, q.2 b = f b (q.1, q.2 y) := by
  obtain ⟨r, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType A B›
  let pt (φ : B → ℂ) (k : Fin r) := φ (π (.X k))
  have ev {φ : B →+* ℂ} {w} (e : φ.comp (algebraMap A B) = t w) (q) : q.eval₂ (t w) (pt φ) = φ (π q) := by
    induction q using MvPolynomial.induction_on <;> simp_all [pt, ← e]
  have lift {b} (hb : b ∈ (RingHom.ker (t z₀)).map (algebraMap A B)) :
      ∃ q, π q = b ∧ ∀ v, q.eval₂ (t z₀) v = 0 := by
    rw [← π.comp_algebraMap, ← Ideal.map_map] at hb
    obtain ⟨q, hq, e⟩ := (Ideal.mem_map_iff_of_surjective _ hπ).1 hb
    refine ⟨q, e, fun v => (Ideal.map_le_iff_le_comap (K := RingHom.ker (MvPolynomial.eval₂Hom (t z₀) v))).2
      (fun a ha => ?_) hq⟩
    simpa using ha
  choose c s a hs h using fun k => h (π (.X k))
  choose R hR hR₀ using fun k => lift (h k)
  choose P hP using hπ
  let Ψ (q : (E × ℂ) × (Fin r → ℂ)) : Fin r → ℂ := q.2 - fun k => t q.1.1 (c k) +
    ((P (a k)).eval₂ (t q.1.1) q.2 * q.1.2 + (R k).eval₂ (t q.1.1) q.2) / (P (s k)).eval₂ (t q.1.1) q.2
  have ht' (a) : AnalyticAt ℂ (fun q : (E × ℂ) × (Fin r → ℂ) => t q.1.1 a) ((z₀, 0), pt φ₀) :=
    (ht a).comp_of_eq (analyticAt_fst.comp analyticAt_fst) rfl
  have an := analyticAt_eval₂ ht' analyticAt_snd
  have hΨ : AnalyticAt ℂ Ψ ((z₀, 0), pt φ₀) := analyticAt_snd.sub (.pi fun k => (ht' _).add
    ((((an _).mul (analyticAt_snd.comp analyticAt_fst)).add (an _)).div (an _)
      (by simpa only [ev h₀, hP] using hs k)))
  have zero {φ : B →+* ℂ} {w} (e : φ.comp (algebraMap A B) = t w) (hs : ∀ k, φ (s k) ≠ 0) :
      Ψ ((w, φ y), pt φ) = 0 := by
    ext k
    simp only [Ψ, ev e, hP, hR]
    simp [← e, hs, pt]
  have hd : HasFDerivAt (fun v => Ψ ((z₀, 0), v)) (.id ℂ _) (pt φ₀) := by
    simpa [Ψ, hR₀] using hasFDerivAt_sub_const (𝕜 := ℂ) (x := pt φ₀) fun k => t z₀ (c k)
  have hi : (fderiv ℂ Ψ ((z₀, 0), pt φ₀) ∘L .inr ℂ _ _).IsInvertible :=
    ⟨.refl _ _, hd.unique (hΨ.differentiableAt.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _))⟩
  obtain ⟨v, hv, e⟩ : ∃ v : E × ℂ → Fin r → ℂ, AnalyticAt ℂ v (z₀, 0) ∧
      ∀ᶠ q in 𝓝 ((z₀, 0), pt φ₀), Ψ q = Ψ ((z₀, 0), pt φ₀) ↔ v q.1 = q.2 :=
    have hc := hΨ.contDiffAt (n := ω)
    ⟨_, (hc.contDiffAt_implicitFunction (by simp) hi).analyticAt,
      hc.eventually_apply_eq_iff_implicitFunction (by simp) hi⟩
  refine ⟨fun b q => (P b).eval₂ (t q.1) (v q),
    fun b => analyticAt_eval₂ (t := fun q : E × ℂ => t q.1) (fun a => (ht a).comp_of_eq analyticAt_fst rfl) hv _,
    hv.eventually_analyticAt.mono fun q hq b =>
      analyticAt_eval₂ (t := fun _ => t q.1) (fun _ => analyticAt_const) hq.curry_right _, ?_⟩
  rw [← hy] at e
  have hc : Continuous fun q : E × (B → ℂ) => ((q.1, q.2 y), pt q.2) := by fun_prop
  filter_upwards [(hc.tendsto (z₀, φ₀)).eventually e, eventually_all.2 fun k =>
    (((continuous_apply (s k)).comp continuous_snd).tendsto (z₀, ⇑φ₀)).eventually_ne (hs k)]
  rintro ⟨w, _⟩ e hs' φ hφ (rfl : ⇑φ = _) b
  dsimp only at e hφ ⊢
  rw [e.1 ((zero hφ hs').trans (zero h₀ hs).symm), ev hφ, hP]

end MainClauses.AnabelianReciprocity.Forms.Hecke.AbelPrym
