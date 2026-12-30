import Gln.AnabelianGeometry.TeichmullerForms.Prym.ComplexPoints
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Main
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.PeriodMatrices

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.RiemannSurface
open Rigidity Module Filter Set Topology MeasureTheory ComplexConjugate AbcNumberFields.Torelli

variable {F E : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] [Field E] [Algebra ℂ E]
  [IsFunctionField ℂ E] {v : Place ℂ F} {f t x u u' : F} {ψ : ℂ → Place ℂ F} {U : Set ℂ} {z : ℂ}

variable (F) in
abbrev surface : Surf := { C := Place ℂ F }

@[simp] theorem pt_eq_zero (v : Place ℂ F) : (surface F).pt v = 0 :=
  (chartAt_apply v v).trans (eval_uniformizer v)

@[simp] theorem loc_zero (v : Place ℂ F) : (surface F).loc v 0 = v :=
  pt_eq_zero v ▸ (surface F).loc_pt v

theorem eventually_eval_loc (v : Place ℂ F) :
    ∀ᶠ z in 𝓝 ((surface F).pt v), Place.eval ((surface F).loc v z) (uniformizer v) = z :=
  ((surface F).basic_tgt v).mono fun _ hz =>
    (chartAt_apply v _).symm.trans ((surface F).basic_chart_loc hz)

theorem exists_param (ht : v.ord t = 1) : ∃ (ψ : ℂ → Place ℂ F) (U : Set ℂ), (surface F).Param ψ U ∧
    0 ∈ U ∧ ψ 0 = v ∧ ∀ z ∈ U, (ψ z).eval t = z ∧ (ψ z).ord (t - algebraMap ℂ F z) = 1 := by
  obtain ⟨e, hv, he, ho⟩ := exists_chart ht
  have h₀ : e v = 0 := (he v).trans (eval_eq_zero_of_ord_ne_zero (by omega))
  refine ⟨e.symm, e.target, ⟨e.open_target, e.symm.injOn, e.continuousOn_symm, fun z hz => ?_⟩,
    h₀ ▸ e.map_source hv, h₀ ▸ e.left_inv hv, fun z hz => ?_⟩
  · exact (analyticAt_eval_symm he ho hz (uniformizer_mem _)).congr
      (.of_forall fun _ => (chartAt_apply _ _).symm)
  · simpa [← he, e.right_inv hz] using ho _ (e.map_target hz)

theorem holAt_eval (hf : f ∈ v.ring) : (surface F).HolAt 0 (fun w : Place ℂ F => w.eval f) v := by
  rw [Surf.HolAt, Surf.chartCoeff_type_zero_zero]
  rw [← (surface F).loc_pt v] at hf
  exact analyticAt_eval_symm (chartAt_apply v) (ord_of_mem_chartAt_source v) ((surface F).pt_mem v) hf

theorem analyticAt_eval (hψ : (surface F).Param ψ U) (hz : z ∈ U) (hf : f ∈ (ψ z).ring) :
    AnalyticAt ℂ (fun z => (ψ z).eval f) z := by
  simpa only [Surf.pull_zero] using (hψ.holAt_iff hz).1 (holAt_eval hf)

theorem isDiv_eval (hf : f ≠ 0) :
    (surface F).IsDiv 0 (fun w : Place ℂ F => w.eval f) (principalDivisor ℂ f) := by
  refine forall_and.1 fun v : Place ℂ F => ?_
  have h₀ := v.ne_zero_of_ord_ne_zero (ne_zero_of_eq_one (ord_uniformizer v))
  obtain ⟨u, hu, e⟩ : ∃ u, v.eval u ≠ 0 ∧ f = u * uniformizer v ^ v.ord f := by
    refine ⟨f * uniformizer v ^ (-v.ord f), eval_ne_zero_iff.2 ⟨mul_ne_zero hf (zpow_ne_zero _ h₀), ?_⟩, ?_⟩
    · rw [v.ord_mul hf (zpow_ne_zero _ h₀), v.ord_zpow, ord_uniformizer, mul_one, add_neg_cancel]
    · simp [zpow_ne_zero _ h₀]
  have an := holAt_eval (mem_of_eval_ne_zero hu)
  have ev : ∀ᶠ z in 𝓝[≠] (surface F).pt v, (surface F).rd 0 0 (fun w : Place ℂ F => w.eval f) v z =
      (z - (surface F).pt v) ^ v.ord f • (surface F).rd 0 0 (fun w : Place ℂ F => w.eval u) v z := by
    refine eventually_nhdsWithin_iff.2 ((eventually_eval_loc v).mono fun z hz ne => ?_)
    replace ne : z ≠ 0 := by simpa using ne
    have p := eval_zpow (hz.trans_ne ne) (v.ord f)
    rw [hz] at p
    simpa [Surf.chartCoeff_type_zero_zero, ← e, p, mul_comm (z ^ v.ord f)] using
      eval_mul_of_ne_zero (p.trans_ne (zpow_ne_zero _ ne)) u
  have mer := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.2 ⟨_, _, an, ev⟩
  exact ⟨mer, (meromorphicOrderAt_eq_int_iff mer).2 ⟨_, an, by rwa [Surf.chartCoeff_center], ev⟩⟩

theorem meromorphic_eval₂ (f : F) : (surface F).IsMeromorphicTensor 0 fun w : Place ℂ F => w.eval f := by
  obtain rfl | hf := eq_or_ne f 0
  exacts [fun v => (holAt_eval (zero_mem _)).merAt, (isDiv_eval hf).1]

theorem isDiv_unique {S : Surf} {p : ℤ} {a : S.C → ℂ} {D D' : S.C →₀ ℤ} (h : S.IsDiv p a D)
    (h' : S.IsDiv p a D') : D = D' :=
  Finsupp.ext fun P => WithTop.coe_injective ((h.2 P).symm.trans (h'.2 P))

theorem exists_algHom (Φ : (surface F).MeromorphicFunctionField₃) :
    ∃ ι : F →ₐ[ℂ] Φ.F, ∀ f, Φ.r (ι f) =ᶠ[cofinite] fun v : Place ℂ F => v.eval f := by
  choose ι hι using fun f => Φ.onto _ (meromorphic_eval₂ f)
  have const (c : ℂ) : ι (algebraMap ℂ F c) = algebraMap ℂ Φ.F c :=
    Φ.eq_of_r ((hι _).trans (by simp [Φ.const]))
  exact ⟨{
    toFun := ι
    map_one' := by simpa using const 1
    map_zero' := by simpa using const 0
    commutes' := const
    map_add' f h := Φ.eq_of_r (((hι _).trans (eventually_eval_add ℂ f h)).trans
      ((Φ.add _ _).trans ((hι f).add (hι h))).symm)
    map_mul' f h := Φ.eq_of_r (((hι _).trans (eventually_eval_mul ℂ f h)).trans
      ((Φ.mul _ _).trans ((hι f).mul (hι h))).symm) }, hι⟩

theorem exists_eval_eq {a : Place ℂ F → ℂ} (ha : (surface F).IsMeromorphicTensor 0 a) :
    ∃ f : F, ∀ᶠ v : Place ℂ F in cofinite, v.eval f = a v := by
  obtain ⟨Φ⟩ := (surface F).exists_functionField₂
  obtain ⟨ι, hι⟩ := exists_algHom Φ
  obtain ⟨h, hh⟩ := Φ.onto a ha
  suffices ∃ f, ι f = h from this.imp fun f (hf : ι f = h) => (hι f).symm.trans (hf ▸ hh)
  by_contra! new
  obtain ⟨P, hP, mem⟩ : ∃ P : Divisor ℂ F, 0 ≤ P ∧ h ∈ Φ.V.L P :=
    ⟨(Φ.V.dv h)⁻, negPart_nonneg _, .inr (neg_le_iff_add_nonneg'.1 (neg_le_negPart _))⟩
  have := Divisor.degree_nonneg hP
  obtain ⟨D, hD, deg⟩ : ∃ D : Divisor ℂ F, 0 ≤ D ∧ D.degree = P.degree + 2 * genus ℂ F :=
    ⟨.single (Classical.arbitrary _) _, Finsupp.single_nonneg.2 (by positivity), Finsupp.degree_single _ _⟩
  have sub (f : sections D) : ι f ∈ Φ.V.L D := or_iff_not_imp_left.2 fun h₀ => by
    have hf := (map_ne_zero ι).1 h₀
    rw [isDiv_unique ((Φ.div _ h₀).congr (hι f)) (isDiv_eval hf)]
    exact (mem_sections.1 f.2).resolve_left hf
  let j := ι.toLinearMap ∘ₗ (sections D).subtype
  let T := (j.coprod (LinearMap.mulRight ℂ h ∘ₗ j)).codRestrict (Φ.V.L (D + P)) fun p =>
    add_mem (Φ.V.L_mono (le_add_of_nonneg_right hP) (sub p.1)) (Φ.V.mul_mem_L (sub p.2) mem)
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 <| by
    rintro ⟨f, g⟩ e
    replace e : ι f + ι g * h = 0 := congrArg Subtype.val e
    by_cases hg : g = 0
    · simpa [hg] using e
    refine (new (-f / g) ?_).elim
    rw [map_div₀, map_neg, div_eq_iff (by simpa)]
    linear_combination -e
  have := Φ.V.finite_L (D + P)
  have h₁ : _ ≤ Φ.V.l (D + P) := T.finrank_le_finrank_of_injective inj
  have h₂ : (Φ.V.l (D + P) : ℤ) ≤ 1 + (D.degree + P.degree) := by
    simpa [Φ.V.l_zero] using Φ.V.l_le_add (add_nonneg hD hP)
  have h₃ := finrank_sections_of_lt (D := D) (by omega)
  rw [finrank_prod] at h₁
  omega

theorem exists_eval_eq_of_isDiv {a : Place ℂ F → ℂ} {D : Divisor ℂ F} (ha : (surface F).IsDiv 0 a D) :
    ∃ f : F, f ≠ 0 ∧ principalDivisor ℂ f = D ∧ ∀ᶠ v : Place ℂ F in cofinite, v.eval f = a v := by
  obtain ⟨f, hf⟩ := exists_eval_eq ha.1
  obtain ⟨v, e, ne⟩ := (hf.and ha.eventually_ne).exists
  have h₀ := (eval_ne_zero_iff.1 (e.trans_ne ne)).1
  exact ⟨f, h₀, isDiv_unique ((isDiv_eval h₀).congr hf) ha, hf⟩

theorem exists_isDiv_iff {D : Divisor ℂ F} :
    (∃ a, (surface F).IsDiv 0 a D) ↔ ∃ f : F, f ≠ 0 ∧ principalDivisor ℂ f = D :=
  ⟨fun ⟨_, ha⟩ => (exists_eval_eq_of_isDiv ha).imp fun _ h => ⟨h.1, h.2.1⟩,
    fun ⟨_, hf, e⟩ => ⟨_, e ▸ isDiv_eval hf⟩⟩

def form (x u : F) (v : Place ℂ F) : ℂ := v.eval (u * derivative ℂ (uniformizer v) x)

theorem form_mul_derivative (hx : Transcendental ℂ x) (u f : F) :
    form x (u * derivative ℂ x f) = form f u := by
  ext v
  rw [form, form, mul_assoc, derivative_mul_derivative hx]

theorem form_eq_mul (hx : x ∈ v.ring) (hu : u ∈ v.ring) : form x u v = v.eval u * form x 1 v := by
  rw [form, form, one_mul, eval_mul hu (v.derivative_mem (ord_uniformizer v) hx)]

theorem form_eq_mul_of_ne_zero (hx : form x 1 v ≠ 0) (u : F) : form x u v = v.eval u * form x 1 v := by
  simp only [form, one_mul] at hx ⊢
  exact eval_mul_of_ne_zero hx u

theorem deriv_eval (hψ : (surface F).Param ψ U) (hz : z ∈ U) (hf : f ∈ (ψ z).ring) :
    deriv (fun z => (ψ z).eval f) z = form f 1 (ψ z) * (surface F).jac ψ z := by
  rw [form, one_mul]
  exact (hasDerivAt_eval (c := 0) (hψ.map_nhds hz).le (by simp [ord_uniformizer])
    ((hψ.an z hz).differentiableAt.hasDerivAt.congr_of_eventuallyEq
      (.of_forall fun _ => (chartAt_apply _ _).symm)) hf).deriv

theorem deriv_eval_loc (hf : f ∈ v.ring) :
    deriv (fun z => Place.eval ((surface F).loc v z) f) ((surface F).pt v) = form f 1 v := by
  rw [deriv_eval (Surf.param_loc _) (Surf.pt_mem _) (by simpa), Surf.jac_loc_pt, Surf.loc_pt, mul_one]

theorem del_eval (hf : f ∈ v.ring) :
    (surface F).del 0 (fun w : Place ℂ F => w.eval f) v = form f 1 v := by
  have := Surf.basic_del_jac ((surface F).param_loc v) ((surface F).pt_mem v)
    (holAt_eval (f := f) (by simpa))
  rwa [Surf.jac_loc_pt, Surf.loc_pt, mul_one, deriv_eval_loc hf] at this

theorem pull_form (hψ : (surface F).Param ψ U) (hz : z ∈ U) (hx : x ∈ (ψ z).ring) (hu : u ∈ (ψ z).ring) :
    (surface F).pull 1 0 (form x u) ψ z = (ψ z).eval u * deriv (fun z => (ψ z).eval x) z := by
  simp [Surf.pull, deriv_eval hψ hz hx, form_eq_mul hx hu, mul_assoc]

theorem chart_coefficient_form (x u : F) (v : Place ℂ F) : (surface F).rd 1 0 (form x u) v =ᶠ[𝓝 ((surface F).pt v)]
    (surface F).rd 0 0 (fun w : Place ℂ F => w.eval (u * derivative ℂ (uniformizer v) x)) v := by
  filter_upwards [(surface F).basic_tgt v, EventuallyEq.deriv (eventually_eval_loc v),
    ((surface F).basic_tendsto_loc v).eventually (eventually_mem_ring (uniformizer_mem v))] with z hz e tm
  rw [deriv_eval (Surf.param_loc _) hz tm, deriv_id''] at e
  rw [Surf.chartCoeff_type_zero_zero, Surf.rd, Surf.pull, ← form_mul_derivative (transcendental_uniformizer v),
    form_eq_mul_of_ne_zero (left_ne_zero_of_mul_eq_one e)]
  simp [mul_assoc, e]

theorem isDiv_form (hx : Transcendental ℂ x) (hu : u ≠ 0) :
    (surface F).IsDiv 1 (form x u) (principalDivisor ℂ u + canonicalDivisor ℂ x) := by
  refine forall_and.1 fun v : Place ℂ F => ?_
  have e := (chart_coefficient_form x u v).filter_mono (nhdsWithin_le_nhds (s := {(surface F).pt v}ᶜ))
  have h₀ := (derivative_ne_zero_iff (transcendental_uniformizer v)).2 hx
  refine ⟨MeromorphicAt.congr (meromorphic_eval₂ _ v) e.symm,
    ((meromorphicOrderAt_congr e).trans ((isDiv_eval (mul_ne_zero hu h₀)).2 v)).trans ?_⟩
  simp [v.ord_mul hu h₀, canonicalDivisor_apply x (ord_uniformizer v)]

theorem eventually_form_ne_zero (hx : Transcendental ℂ x) : ∀ᶠ v : Place ℂ F in cofinite, form x 1 v ≠ 0 :=
  (isDiv_form hx one_ne_zero).eventually_ne

theorem mul_derivative_mem (hu : u ∈ sections (canonicalDivisor ℂ x)) (v : Place ℂ F) :
    u * derivative ℂ (uniformizer v) x ∈ v.ring := by
  by_cases hx : IsAlgebraic ℂ x
  · simp [derivation_eq_zero_of_isAlgebraic _ hx]
  · simpa using (mem_sections_smul_canonicalDivisor hx (m := 1)).1 (by simpa) v _ (ord_uniformizer v)

theorem holAt_form (hu : u ∈ sections (canonicalDivisor ℂ x)) (v : Place ℂ F) :
    (surface F).HolAt 1 (form x u) v :=
  AnalyticAt.congr (holAt_eval (mul_derivative_mem hu v)) (chart_coefficient_form x u v).symm

theorem form_injective (hx : Transcendental ℂ x) : Function.Injective (form x) := fun u u' e =>
  eq_of_frequently_eval_eq <| (eventually_form_ne_zero hx).frequently.mono fun v hv =>
    mul_right_cancel₀ hv (by rw [← form_eq_mul_of_ne_zero hv, ← form_eq_mul_of_ne_zero hv, e])

@[simps] def formMap (x : F) : sections (canonicalDivisor ℂ x) →ₗ[ℂ] Place ℂ F → ℂ where
  toFun u := form x u
  map_add' u u' := funext fun v => by
    simpa [form, add_mul] using eval_add (mul_derivative_mem u.2 v) (mul_derivative_mem u'.2 v)
  map_smul' c u := funext fun v => by simp [form, eval_smul]

theorem exists_form_eq (hx : Transcendental ℂ x) {a : Place ℂ F → ℂ} (ha : ∀ v, (surface F).HolAt 1 a v) :
    ∃ u ∈ sections (canonicalDivisor ℂ x), form x u = a := by
  obtain ⟨u, hu⟩ := exists_eval_eq (a := fun v => a v * (form x 1 v)⁻¹) fun v => by
    simpa only [add_neg_cancel] using (ha v).merAt.mul ((isDiv_form hx one_ne_zero).1 v).inv
  have e : form x u =ᶠ[cofinite] a := by
    filter_upwards [hu, eventually_form_ne_zero hx] with v e hv
    rw [form_eq_mul_of_ne_zero hv, e, inv_mul_cancel_right₀ hv]
  have mem : u ∈ sections (canonicalDivisor ℂ x) := mem_sections.2 <| or_iff_not_imp_left.2 fun h₀ v =>
    WithTop.coe_nonneg.1 ((ha v).ord_nonneg.trans_eq (((isDiv_form hx h₀).congr e).2 v))
  refine ⟨u, mem, funext fun v => ?_⟩
  exact ((holAt_form mem v).smoothAt.surfaceContDiffAt_of_smoothAt 0).eq_of_frequently ((ha v).smoothAt.surfaceContDiffAt_of_smoothAt 0)
    ((e.filter_mono (nhdsNE_le_cofinite v)).frequently.filter_mono nhdsWithin_le_nhds)

variable (F) in
theorem genus_surface : (surface F).genus = genus ℂ F := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := ℂ) (F := F)
  have : {a | ∀ v, (surface F).HolAt 1 a v} = ((formMap x).range : Set (Place ℂ F → ℂ)) :=
    Set.ext fun a => ⟨fun ha => by simpa [formMap] using exists_form_eq hx ha,
      fun ⟨u, e⟩ => e ▸ holAt_form u.2⟩
  rw [Surf.genus, this, Submodule.span_eq, ← finrank_sections_canonicalDivisor hx]
  exact LinearMap.finrank_range_of_inj ((form_injective hx).comp Subtype.val_injective)

theorem int_form_mul_conj (hx : Transcendental ℂ x) (hu : u ∈ sections (canonicalDivisor ℂ x))
    (hu' : u' ∈ sections (canonicalDivisor ℂ x)) :
    Integrable (fun z : ℂ => ∑ᶠ (v : Place ℂ F) (_ : v.eval x = z), v.eval u * conj (v.eval u')) ∧
      (surface F).int (fun v => form x u v * conj (form x u' v)) =
        ∫ z : ℂ, ∑ᶠ (v : Place ℂ F) (_ : v.eval x = z), v.eval u * conj (v.eval u') := by
  have good := (eventually_form_ne_zero hx).and ((eventually_cofinite_mem ℂ x).mono fun _ => del_eval)
  obtain ⟨h₁, h₂⟩ := Surf.push_int (meromorphic_eval₂ x)
    (fun h => (good.and h).exists.elim fun v h => h.1.1 (h.1.2.symm.trans h.2))
    (Surf.areaIntegrable_of_surfaceContDiffAt fun v => ((holAt_form hu v).smoothAt.mul (holAt_form hu' v).smoothAt.conj).surfaceContDiffAt_of_smoothAt 0)
  refine (fun e => ⟨h₁.congr e, h₂.trans (integral_congr_ae e)⟩) ?_
  filter_upwards [((eventually_cofinite.1 good).image fun v => v.eval x).countable.ae_notMem volume] with z hz
  refine finsum_congr fun v => finsum_congr fun hv => ?_
  obtain ⟨h₀, e⟩ := not_not.1 fun h => hz ⟨v, h, hv⟩
  rw [e, div_eq_iff (by simpa), form_eq_mul_of_ne_zero h₀ u, form_eq_mul_of_ne_zero h₀ u', map_mul,
    Complex.ofReal_pow, ← Complex.mul_conj']
  ring

theorem analyticAt_comap (φ : F →ₐ[ℂ] E) {ψ : ℂ → Place ℂ E} (hψ : (surface E).Param ψ U) (hz : z ∈ U) :
    AnalyticAt ℂ (chartAt ℂ ((ψ z).comap φ) ∘ Place.comap φ ∘ ψ) z := by
  simp only [Function.comp_def, chartAt_apply, eval_comap]
  exact analyticAt_eval hψ hz (uniformizer_mem ((ψ z).comap φ))

theorem back_form (φ : F →ₐ[ℂ] E) (hu : u ∈ sections (canonicalDivisor ℂ x)) :
    (surface E).back (surface F) (Place.comap φ) 1 0 (form x u) = form (φ x) (φ u) := by
  refine funext fun w : Place ℂ E => ?_
  have tm : φ (uniformizer (w.comap φ)) ∈ w.ring := uniformizer_mem (w.comap φ)
  simp only [Surf.back, Surf.pull, Surf.jac, Function.comp_def, Surf.loc_pt, chartAt_apply, eval_comap,
    deriv_eval_loc tm, zpow_one, zpow_zero, mul_one]
  rw [form, eval_comap, ← form_eq_mul (u := φ _) tm (mul_derivative_mem hu (w.comap φ)), map_mul,
    map_derivative, form_mul_derivative]
  exact mt (isAlgebraic_algHom_iff φ φ.injective).1 (transcendental_uniformizer _)

@[simps] def comapHomeomorph (φ : F ≃ₐ[ℂ] E) : Place ℂ E ≃ₜ Place ℂ F where
  toFun := Place.comap φ.toAlgHom
  invFun := Place.comap φ.symm.toAlgHom
  left_inv w := by ext; simp [Place.comap]
  right_inv v := by ext; simp [Place.comap]
  continuous_toFun := continuous_comap _
  continuous_invFun := continuous_comap _

theorem param_comapHomeomorph (φ : E ≃ₐ[ℂ] F) (hψ : (surface F).Param ψ U) :
    (surface E).Param (comapHomeomorph φ ∘ ψ) U :=
  ⟨hψ.isOpen, (comapHomeomorph φ).injective.comp_injOn hψ.inj,
    (comapHomeomorph φ).continuous.comp_continuousOn hψ.cont, fun _ => analyticAt_comap φ.toAlgHom hψ⟩

theorem isIso_comapHomeomorph (φ : F ≃ₐ[ℂ] E) : (surface E).IsIso (surface F) (comapHomeomorph φ) :=
  ⟨fun _ _ => param_comapHomeomorph φ, fun _ _ => param_comapHomeomorph φ.symm⟩

end MainClauses.AnabelianReciprocity.Forms.Prym.RiemannSurface
