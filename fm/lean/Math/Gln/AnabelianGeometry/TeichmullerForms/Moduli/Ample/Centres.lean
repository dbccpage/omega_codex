import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Ample.PeriodMetric
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Analytification
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Affine

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
open Filter Topology Asymptotics Transfer Transfer.Analytic
open Hecke (ComplexPoint IsAnalytification)

variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} {C : Coordinates F d} {ι : Qbar →+* ℂ}
  {R : AffineModel C} {K W : IntermediateField Qbar F} {t t' : Set F} {s f : F}

theorem div_mem_ring (ht : R.Inverts t) (hf : f ∈ t) (hs : s ∈ t) : f / s ∈ R.ring :=
  div_eq_mul_inv f s ▸ mul_mem (ht f hf).1 (ht s hs).2

theorem value_div_mul (ht : R.Inverts t) (hf : f ∈ t) (hs : s ∈ t) (h₀ : s ≠ 0) (r : R.domain ι) :
    value (f / s) r * value s r = value f r := by
  rw [← value_mul r (div_mem_ring ht hf hs) (ht s hs).1, div_mul_cancel₀ _ h₀]

theorem chart_le_ring (hR : R.IsModelOf W) (hK : K ≤ W) (ht : R.Inverts t) (s) (hs : s ∈ t) :
    chart K t s ≤ R.ring := fun _ hf =>
  hR.mem_of_isIntegral (hK hf.1) <| (mem_chart.1 hf).2.map_of_comp_eq (Subalgebra.inclusion
    (Algebra.adjoin_le (Set.image_subset_iff.2 fun _ h => div_mem_ring ht h hs))).toRingHom (.id F) rfl

structure IsCentreMap (q : R.domain ι → ComplexPoint ι K t) : Prop where
  inverts : R.Inverts t
  chart_le : ∀ s ∈ t, chart K t s ≤ R.ring
  continuous : Continuous q
  value_eq : ∀ r, ∀ f ∈ R.ring, f ∈ (q r).ring → q r f = value f r

variable (ι) in
theorem exists_isCentreMap (hR : R.IsModelOf W) (ht : IsLinearSystem W t) (hu : R.Inverts t) :
    ∃ q : R.domain ι → ComplexPoint ι W t, IsCentreMap q := by
  obtain ⟨s, hs⟩ := ht.nonempty
  have hle := chart_le_ring hR le_rfl hu
  choose q hq e using fun r : R.domain ι => (ComplexPoint.existsUnique_of_hom ht hs
    ((eval r).comp (Subalgebra.inclusion (hle s hs)).toRingHom) (value_algebraMap r)).exists
  replace e (r) {f} (hf : f ∈ chart W t s) : q r f = value f r := e r ⟨f, hf⟩
  refine ⟨q, hu, hle, continuous_iff_continuousAt.2 fun r => (hq r).tendsto ht (.of_forall hq) fun f hf => ?_,
    fun r f hf h => ?_⟩
  · simpa only [e _ hf] using (continuous_value f).tendsto r
  · obtain ⟨b, hb, h₀, h⟩ := ((hq r).mem_ring_iff ht).1 h
    rw [(q r).value_eq_div h₀ ((hq r).2 h), e r h, value_mul r (hle s hs hb) hf, ← e r hb,
      mul_div_cancel_left₀ _ h₀]

namespace IsCentreMap
variable {q : R.domain ι → ComplexPoint ι W t} (hq : IsCentreMap q) {x : ComplexPoint ι W t}
include hq

theorem comp (hR : R.IsModelOf W) (hK : K ≤ W) (ht : IsLinearSystem K t') (hu : R.Inverts t')
    {π : ComplexPoint ι W t → ComplexPoint ι K t'} (hπ : ∀ x, ComplexPoint.LiesOver x (π x)) :
    IsCentreMap (π ∘ q) :=
  ⟨hu, chart_le_ring hR hK hu, (ComplexPoint.continuous_of_liesOver ht hπ).comp hq.continuous,
    fun r f hf h => (hπ _ f h).2.symm.trans (hq.value_eq r f hf (hπ _ f h).1)⟩

theorem eventuallyEq (hf : f ∈ R.ring) (hx : f ∈ x.ring) : (fun r => q r f) =ᶠ[comap q (𝓝 x)] value f :=
  (((ComplexPoint.isOpen_mem_ring f).eventually_mem hx).comap q).mono fun r => hq.value_eq r f hf

theorem tendsto_value (hf : f ∈ R.ring) (hx : f ∈ x.ring) : Tendsto (value f) (comap q (𝓝 x)) (𝓝 (x f)) :=
  ((ComplexPoint.continuousAt_value hx).tendsto.comp tendsto_comap).congr' (hq.eventuallyEq hf hx)

theorem smoothAt {r : R.domain ι} (hf : f ∈ R.ring) (hr : f ∈ (q r).ring) : SmoothAt ℂ (fun r => q r f) r :=
  (smoothAt_value r f).congr ((hq.continuous.tendsto r).le_comap (hq.eventuallyEq hf hr))

theorem deriv_eq {g : ℕ} {P : Hecke.PeriodMap _ g} (h : IsHolomorphicMap P q) {r : R.domain ι}
    (hf : f ∈ R.ring) (hr : f ∈ (q r).ring) (ξ : Fin d → ℂ) :
    (Tangent.mk h r ξ).deriv (fun x => x f) = diff (value f) r ξ := by
  rw [← diff_congr ((hq.eventuallyEq hf hr).filter_mono (hq.continuous.tendsto r).le_comap), diff,
    ((hq.smoothAt hf hr).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  rfl

end IsCentreMap

def fubiniStudy (ht : IsLinearSystem K t) (r : R.domain ι) : ℝ :=
  Real.log (∑ s ∈ ht.finite.toFinset, ‖value s r‖ ^ 2)

section fubiniStudy
variable (ht : IsLinearSystem K t) (hu : R.Inverts t) (r : R.domain ι)
include ht

theorem size_sq_le : size t r ^ 2 ≤ ∑ s ∈ ht.finite.toFinset, ‖value s r‖ ^ 2 := by
  obtain ⟨s, hs, e⟩ := exists_size_eq r ht.finite ht.nonempty
  exact e ▸ Finset.single_le_sum (f := (‖value · r‖ ^ 2)) (fun _ _ => by positivity) (by simpa)

include hu

theorem size_ne_zero : size t r ≠ 0 := by
  obtain ⟨s, hs, e⟩ := exists_size_eq r ht.finite ht.nonempty
  exact e ▸ norm_ne_zero_iff.2 (hu.value_ne_zero r hs (ht.ne_zero hs))

theorem smoothAt_fubiniStudy : SmoothAt ℝ (fubiniStudy ht) r :=
  (smoothPshAt_log_sum_norm_sq (fun s _ => smoothAt_value r s)
    ((sq_pos_of_ne_zero (size_ne_zero ht hu r)).trans_le (size_sq_le ht r)).ne').smoothAt

theorem levi_fubiniStudy_le (hs : s ∈ t) (ξ : Fin d → ℂ) :
    levi (fubiniStudy ht) r ξ ≤ ∑ f ∈ ht.finite.toFinset, ‖diff (value (f / s)) r ξ‖ ^ 2 := by
  have h₁ (r : R.domain ι) : 1 ≤ ∑ f ∈ ht.finite.toFinset, ‖value (f / s) r‖ ^ 2 :=
    le_trans (by simp [ht.ne_zero hs]) <| Finset.single_le_sum (f := fun f => ‖value (f / s) r‖ ^ 2)
      (fun _ _ => by positivity) (ht.finite.mem_toFinset.2 hs)
  have h₂ (r) := (one_pos.trans_le (h₁ r)).ne'
  have h₃ (r : R.domain ι) : ∑ f ∈ {s}, ‖value f r‖ ^ 2 ≠ 0 := by
    simpa using hu.value_ne_zero r hs (ht.ne_zero hs)
  have e : fubiniStudy ht = fun r : R.domain ι => Real.log (∑ f ∈ ht.finite.toFinset, ‖value (f / s) r‖ ^ 2) +
      Real.log (∑ f ∈ {s}, ‖value f r‖ ^ 2) := funext fun r => by
    rw [← Real.log_mul (h₂ r) (h₃ r), Finset.sum_singleton, Finset.sum_mul]
    refine congrArg Real.log (Finset.sum_congr rfl fun f hf => ?_)
    rw [← mul_pow, ← norm_mul, value_div_mul hu (by simpa using hf) hs (ht.ne_zero hs)]
  rw [e, levi_add ξ (smoothPshAt_log_sum_norm_sq (fun _ _ => smoothAt_value r _) (h₂ r)).smoothAt
      (smoothPshAt_log_sum_norm_sq (fun _ _ => smoothAt_value r _) (h₃ r)).smoothAt,
    levi_log_sum_norm_sq ξ (fun _ _ => smoothAt_value r _) (h₂ r),
    levi_log_sum_norm_sq ξ (fun _ _ => smoothAt_value r _) (h₃ r)]
  simp only [Finset.sum_singleton, norm_mul, Complex.norm_conj, mul_pow, sub_self, zero_div, add_zero]
  rw [div_le_iff₀' (sq_pos_of_ne_zero (h₂ r))]
  exact (sub_le_self _ (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (h₁ r) two_ne_zero) (by positivity))

end fubiniStudy

variable {p : ℕ} [Fact p.Prime] {A : PeriodMap p F} {P : Hecke.PeriodMap (ComplexPoint ι A.X A.t) A.genus}
  (hP : IsAnalytification A P) {q : R.domain ι → ComplexPoint ι A.X A.t} {x : ComplexPoint ι A.X A.t}
include hP

theorem exists_analyticAt_chart (hs : x.InChart s) {φ : _ → ℂ} (hφ : P.HolomorphicAt φ x) :
    ∃ (n : Type) (_ : Fintype n) (a : n → F) (G : (n → ℂ) → ℂ), (∀ i, a i ∈ chart A.X A.t s) ∧
      AnalyticAt ℂ G (fun i => x (a i)) ∧ φ =ᶠ[𝓝 x] G ∘ fun y i => y (a i) := by
  have ht := A.isLinearSystem
  obtain ⟨m, a, G, ha, hG, e⟩ := hP.exists_analyticAt x φ hφ
  choose b hb h₀ ha using fun i => (hs.mem_ring_iff ht).1 (ha i)
  have h : ∀ᶠ y in 𝓝 x, (fun i => y (a i)) = fun i => y (b i * a i) / y (b i) := by
    filter_upwards [hs.eventually ht,
      eventually_all.2 fun i => (ComplexPoint.continuousAt_value (hs.2 (hb i))).eventually_ne (h₀ i)]
      with y hs h₀ using funext fun i => y.value_eq_div (h₀ i) (hs.2 (ha i))
  refine ⟨Fin m ⊕ Fin m, inferInstance, Sum.elim (b * a) b, G ∘ fun v i => v (.inl i) / v (.inr i),
    Sum.forall.2 ⟨ha, hb⟩, hG.comp_of_eq (.pi fun i => ?_) h.self_of_nhds.symm,
    (e.and h).mono fun y h => h.1.trans (congrArg G h.2)⟩
  have hc (v : Fin m ⊕ Fin m → ℂ) (j) : AnalyticAt ℂ (fun v : _ → ℂ => v j) v :=
    analyticAt_pi_iff.1 analyticAt_id j
  exact (hc _ _).fun_div (hc _ _) (h₀ i)

theorem IsCentreMap.isHolomorphicMap (hq : IsCentreMap q) : IsHolomorphicMap P q := by
  refine ⟨hq.continuous, fun r φ hφ => ?_⟩
  obtain ⟨s, hs⟩ := (q r).exists_inChart
  obtain ⟨n, _, a, G, ha, hG, e⟩ := exists_analyticAt_chart hP hs hφ
  exact (((smoothAt_pi (f := fun r i => q r (a i))).2 fun i => hq.smoothAt (hq.chart_le s hs.1 (ha i))
    (hs.2 (ha i))).comp hG.contDiffAt).congr (e.comp_tendsto (hq.continuous.tendsto r))

variable (C) in
theorem exists_levi_fubiniStudy_le : ∃ c : ℕ, ∀ (R : AffineModel C) (q : R.domain ι → ComplexPoint ι A.X A.t),
    IsCentreMap q → ∀ r ξ, levi (fubiniStudy A.isLinearSystem) r ξ ≤ c * realForm (periodMetric P q r) ξ ξ := by
  have ht := A.isLinearSystem
  have := ComplexPoint.compactSpace (ι := ι) ht
  refine (exists_uniform_constant (Tangent.base (d := d) (P := P)) (Q := fun c v => ∃ s, v.base.InChart s ∧
    ∑ f ∈ ht.finite.toFinset, ‖v.deriv fun x => x (f / s)‖ ^ 2 ≤ c * v.lengthSq) ?_ fun x => ?_).imp
      fun c hc R q hq r ξ => ?_
  · exact fun v _ _ hc ⟨s, hs, h⟩ => ⟨s, hs, h.trans (mul_le_mul_of_nonneg_right hc v.lengthSq_nonneg)⟩
  · obtain ⟨s, hs⟩ := x.exists_inChart
    refine (IsBigO.fun_sum fun f hf => Tangent.isBigO_lengthSq (v := fun v : Tangent d P => v) tendsto_comap
      (hP.holomorphicAt x _ (hs.2 (div_mem_chart ht hs.1 (ht.finite.mem_toFinset.1 hf))))).bound.imp
        fun c hc => ?_
    filter_upwards [hc, (hs.eventually ht).comap _] with v hc hs
    exact ⟨s, hs, (Real.le_norm_self _).trans (by rwa [Real.norm_of_nonneg v.lengthSq_nonneg] at hc)⟩
  obtain ⟨s, hs, h⟩ := hc ⟨hq.isHolomorphicMap hP, r, ξ⟩
  refine ((levi_fubiniStudy_le ht hq.inverts r hs.1 ξ).trans_eq (Finset.sum_congr rfl fun f hf => ?_)).trans h
  have hf := div_mem_chart ht hs.1 (ht.finite.mem_toFinset.1 hf)
  rw [hq.deriv_eq _ (hq.chart_le s hs.1 hf) (hs.2 hf)]

variable (hq : IsCentreMap q) {l : Filter (R.domain ι × (Fin d → ℂ))} (hl : Tendsto (fun v => q v.1) l (𝓝 x))
include hq hl

theorem IsCentreMap.isBigO_periodMetric (hf : f ∈ R.ring) (hx : f ∈ x.ring) :
    (fun v => ‖diff (value f) v.1 v.2‖ ^ 2) =O[l] fun v => realForm (periodMetric P q v.1) v.2 v.2 := by
  refine EventuallyEq.trans_isBigO ?_ (Tangent.isBigO_lengthSq
    (v := fun v : _ × _ => ⟨hq.isHolomorphicMap hP, v.1, v.2⟩) hl (hP.holomorphicAt x f hx))
  filter_upwards [hl ((ComplexPoint.isOpen_mem_ring f).mem_nhds hx)] with v hv
  rw [hq.deriv_eq _ hf hv]

theorem IsCentreMap.periodMetric_isBigO (hs : x.InChart s) {u : _ → ℝ}
    (hu : ∀ f ∈ chart A.X A.t s, (fun v => diff (value f) v.1 v.2) =O[l] u) :
    (fun v => realForm (periodMetric P q v.1) v.2 v.2) =O[l] fun v => u v ^ 2 := by
  let T (v : R.domain ι × (Fin d → ℂ)) : Tangent d P := ⟨hq.isHolomorphicMap hP, v.1, v.2⟩
  refine Tangent.lengthSq_isBigO (v := T) hl fun φ hφ => ?_
  obtain ⟨n, _, a, G, ha, hG, e⟩ := exists_analyticAt_chart hP hs hφ
  have hR (i) := hq.chart_le s hs.1 (ha i)
  have h₁ := hl.eventually (hs.eventually A.isLinearSystem)
  have h₂ : ∀ᶠ v in l, SmoothAt ℂ (fun r i => q r (a i)) v.1 :=
    h₁.mono fun v h => smoothAt_pi.2 fun i => hq.smoothAt (hR i) (h.2 (ha i))
  refine (Tangent.isBigO_deriv (v := T) hl e hG
    (continuousAt_pi.2 fun i => ComplexPoint.continuousAt_value (hs.2 (ha i))) h₂).trans
    (isBigO_pi.2 fun i => EventuallyEq.trans_isBigO ?_ (hu _ (ha i)))
  filter_upwards [h₁, h₂] with v h₁ h₂
  exact ((T v).deriv_pi h₂ i).trans (hq.deriv_eq _ (hR i) (h₁.2 (ha i)) _)

end MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
