import Mathlib
section

open MeasureTheory Set Function
set_option linter.style.haveILetI false
namespace UnitaryTraceComparison.G1

theorem equivChoice {Γ Y Z : Type*} [Group Γ] [MulAction Γ Y] [MulAction Γ Z] (R : Y → Z → Prop)
    (ex : ∀ y, ∃ z, R y z) (eq : ∀ (g : Γ) y z, R y z → R (g • y) (g • z))
    (st : ∀ (g : Γ) y z, R y z → g • y = y → g • z = z) :
    ∃ c : Y → Z, (∀ y, R y (c y)) ∧ ∀ (g : Γ) y, c (g • y) = g • c y := by
  choose c0 h0 using ex
  let r : Y → Y := fun y => (Quotient.mk (MulAction.orbitRel Γ Y) y).out
  have hr : ∀ y, ∃ g : Γ, g • r y = y := fun y => by
    have : (MulAction.orbitRel Γ Y) y (r y) := Quotient.exact (Quotient.out_eq _).symm
    exact this
  choose a ha using hr
  refine ⟨fun y => a y • c0 (r y), fun y => by simpa [ha] using eq (a y) _ _ (h0 (r y)), fun g y => ?_⟩
  have e : r (g • y) = r y := by
    have : Quotient.mk (MulAction.orbitRel Γ Y) (g • y) = Quotient.mk _ y :=
      Quotient.sound (MulAction.mem_orbit y g)
    simp only [r, this]
  have h1 := ha (g • y)
  rw [e] at h1
  have h2 := st ((a (g • y))⁻¹ * g * a y) _ _ (h0 (r y))
    (by rw [mul_smul, mul_smul, ha, inv_smul_eq_iff, h1])
  simp only [e]
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at h2
  exact h2.symm

section
variable {Γ X H : Type} [Group Γ] [Countable Γ] [Countable X] [MeasurableSpace H] [MulAction Γ X]
  [MulAction Γ H] [MeasurableConstSMul Γ H] {μ : Measure H} [SMulInvariantMeasure Γ H μ]

theorem meas_lemma {D : Set H} (hm : MeasurableSet D) (hD : IsFundamentalDomain Γ D μ) (T : X → H ≃ᵐ H)
    (hT : ∀ x, MeasurePreserving (T x) μ μ) (eq : ∀ (g : Γ) x y, T (g • x) (g • y) = g • T x y)
    (F : X → H → ℂ) (mF : ∀ x, Measurable (F x)) (inv : ∀ (g : Γ) x y, F (g • x) (g • y) = F x y) :
    ∫⁻ y in D, ∑' x, ‖F x y‖ₑ ∂μ = ∫⁻ y in D, ∑' x, ‖F x (T x y)‖ₑ ∂μ ∧
    (∫⁻ y in D, ∑' x, ‖F x y‖ₑ ∂μ < ⊤ →
      ∫ y in D, ∑' x, F x y ∂μ = ∫ y in D, ∑' x, F x (T x y) ∂μ) := by
  letI : MeasurableSpace X := ⊤
  haveI : DiscreteMeasurableSpace X := ⟨fun _ => trivial⟩
  let ν : Measure (X × H) := Measure.sum fun x => μ.map (Prod.mk x)
  have emb : ∀ x : X, MeasurableEmbedding (Prod.mk x : H → X × H) := fun x =>
    measurableEmbedding_prodMk_left x
  have mm : ∀ {β : Type} [MeasurableSpace β] (f : X → H → β), (∀ x, Measurable (f x)) →
      Measurable fun p : X × H => f p.1 p.2 := fun f hf => measurable_from_prod_countable_right hf
  have nu : ∀ s, MeasurableSet s → ν s = ∑' x, μ (Prod.mk x ⁻¹' s) := fun s hs => by
    simp only [ν, Measure.sum_apply _ hs, (emb _).map_apply]
  haveI : MeasurableConstSMul Γ (X × H) := ⟨fun g =>
    mm (fun x y => g • (x, y)) fun x => (measurable_const (a := g • x)).prodMk (measurable_const_smul g)⟩
  haveI : SMulInvariantMeasure Γ (X × H) ν := ⟨fun g s hs => by
    rw [nu _ (measurable_const_smul g hs), nu _ hs, ← (MulAction.toPerm g).tsum_eq fun x => μ (Prod.mk x ⁻¹' s)]
    refine tsum_congr fun x => ?_
    exact measure_preimage_smul μ g (Prod.mk (g • x) ⁻¹' s)⟩
  have fd : ∀ (T : X → H ≃ᵐ H), (∀ x, MeasurePreserving (T x) μ μ) →
      (∀ (g : Γ) x y, T (g • x) (g • y) = g • T x y) →
      IsFundamentalDomain Γ ((fun p : X × H => T p.1 p.2) ⁻¹' D) ν := fun T hT eq => by
    have m := mm (fun x y => T x y) fun x => (T x).measurable
    refine hD.preimage_of_equiv ⟨m, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
      bijective_id fun g p => eq g p.1 p.2
    rw [Measure.map_apply m hs, nu _ (m hs)]
    exact ENNReal.tsum_eq_zero.2 fun x => ((hT x).measure_preimage hs.nullMeasurableSet).trans h0
  have f1 := fd (fun _ => MeasurableEquiv.refl H) (fun _ => MeasurePreserving.id μ) fun _ _ _ => rfl
  have eq' : ∀ (g : Γ) x y, (T (g • x)).symm (g • y) = g • (T x).symm y := fun g x y =>
    (T (g • x)).injective (by rw [eq]; simp)
  have f2 := fd (fun x => (T x).symm) (fun x => (hT x).symm _) eq'
  have res : ∀ (T : X → H ≃ᵐ H), ν.restrict ((fun p : X × H => T p.1 p.2) ⁻¹' D) =
      Measure.sum fun x => (μ.restrict (T x ⁻¹' D)).map (Prod.mk x) := fun T => by
    rw [show ν = Measure.sum _ from rfl, Measure.restrict_sum _ (mm (fun x y => T x y) (fun x => (T x).measurable) hm)]
    congr 1; ext1 x
    rw [(emb x).restrict_map]; rfl
  have L : ∀ (T : X → H ≃ᵐ H), (∀ x, MeasurePreserving (T x) μ μ) →
      ∫⁻ p in (fun p : X × H => (T p.1).symm p.2) ⁻¹' D, ‖F p.1 p.2‖ₑ ∂ν =
        ∑' x, ∫⁻ y in D, ‖F x (T x y)‖ₑ ∂μ := fun T hT => by
    rw [res fun x => (T x).symm, lintegral_sum_measure]
    refine tsum_congr fun x => ?_
    rw [(emb x).lintegral_map, ← (hT x).setLIntegral_comp_preimage_emb (T x).measurableEmbedding]
    simp [← preimage_comp]
  have L' : ∀ (T : X → H ≃ᵐ H), ∫⁻ y in D, ∑' x, ‖F x (T x y)‖ₑ ∂μ = ∑' x, ∫⁻ y in D, ‖F x (T x y)‖ₑ ∂μ :=
    fun T => lintegral_tsum fun x => ((mF x).comp (T x).measurable).enorm.aemeasurable
  have I : ∀ (T : X → H ≃ᵐ H), (∀ x, MeasurePreserving (T x) μ μ) →
      ∫⁻ y in D, ∑' x, ‖F x (T x y)‖ₑ ∂μ < ⊤ →
      ∫ p in (fun p : X × H => (T p.1).symm p.2) ⁻¹' D, F p.1 p.2 ∂ν =
        ∫ y in D, ∑' x, F x (T x y) ∂μ := fun T hT h => by
    rw [L'] at h
    rw [integral_tsum (f := fun x y => F x (T x y)) (fun x => ((mF x).comp (T x).measurable).aestronglyMeasurable) h.ne]
    rw [← L T hT] at h
    have : IntegrableOn (fun p : X × H => F p.1 p.2) _ ν := ⟨(mm F mF).aestronglyMeasurable, h⟩
    rw [IntegrableOn, res fun x => (T x).symm] at this
    rw [res fun x => (T x).symm, integral_sum_measure this]
    refine tsum_congr fun x => ?_
    rw [(emb x).integral_map, ← (hT x).setIntegral_preimage_emb (T x).measurableEmbedding]
    simp [← preimage_comp]
  have e1 : ∫⁻ y in D, ∑' x, ‖F x y‖ₑ ∂μ = ∫⁻ y in D, ∑' x, ‖F x (T x y)‖ₑ ∂μ := by
    rw [L' T, ← L T hT, ← f1.setLIntegral_eq f2 _ fun g p => by simp [inv]]
    exact (L' fun _ => MeasurableEquiv.refl H).trans
      (L (fun _ => MeasurableEquiv.refl H) fun _ => MeasurePreserving.id μ).symm
  refine ⟨e1, fun h => ?_⟩
  rw [← I T hT (e1 ▸ h), ← f1.setIntegral_eq f2 fun g p => by simp [inv]]
  exact (I (fun _ => MeasurableEquiv.refl H) (fun _ => MeasurePreserving.id μ) h).symm
end
end UnitaryTraceComparison.G1
end
section

open MeasureTheory Set Function
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.G1
section
variable {Γ H : Type} [Group Γ] [StarMul Γ] [Group H] (ρ : Γ →* H) (dg : H → H) (φ : H → ℂ) (Ψ : H → H → ℂ)

@[reducible] def act : MulAction Γ H := MulAction.compHom H ρ
variable (Γ) in
def P : Type := {p : Γ × Γ // star p.1 = p.1 ∧ star p.2 * p.1 * p.2 = p.1}
instance : MulAction Γ (P Γ) where
  smul b p := ⟨((star b)⁻¹ * p.1.1 * b⁻¹, b * p.1.2 * b⁻¹), by
    simp [star_mul, p.2.1, mul_assoc], by
    have := p.2.2
    simp only [star_mul, star_inv]
    calc _ = (star b)⁻¹ * (star p.1.2 * p.1.1 * p.1.2) * b⁻¹ := by group
      _ = _ := by rw [this]⟩
  one_smul p := Subtype.ext (by show (_, _) = _; simp)
  mul_smul a b p := Subtype.ext (by
    show (_, _) = ((star a)⁻¹ * ((star b)⁻¹ * p.1.1 * b⁻¹) * a⁻¹, a * (b * p.1.2 * b⁻¹) * a⁻¹)
    simp [star_mul, mul_assoc])
theorem smul_val (b : Γ) (p : P Γ) : (b • p).1 = ((star b)⁻¹ * p.1.1 * b⁻¹, b * p.1.2 * b⁻¹) := rfl
@[reducible] def cY : MulAction Γ Γ where
  smul b g := b * g * b⁻¹
  one_smul g := by show _ * _ * _ = _; simp
  mul_smul a b g := by show _ * _ * _ = a * (b * g * b⁻¹) * a⁻¹; group
@[reducible] def cZ : MulAction Γ (Γ × H) where
  smul b z := (b * z.1 * b⁻¹, ρ b * z.2 * (ρ b)⁻¹)
  one_smul g := by show (_, _) = _; simp
  mul_smul a b g := by
    show (_, _) = (a * (b * g.1 * b⁻¹) * a⁻¹, ρ a * (ρ b * g.2 * (ρ b)⁻¹) * (ρ a)⁻¹)
    simp [mul_assoc]

structure R (γ D : Γ) (k : H) : Prop where
  c1 : ∀ c, c * γ = γ * c → c * D = D * c
  c2 : ∀ c, c * γ = γ * c → ρ c * k = k * ρ c
  tw : ∀ u, star γ * u * γ = u → star D * u * γ = u * D
  ev : ∀ h, star h = h → star γ * h * γ = h → ∀ x,
    φ (dg (k * x) * ρ (h * D) * (k * x)) = Ψ (dg x * ρ h * x) (x⁻¹ * ρ γ * x)

variable {ρ dg φ Ψ}
theorem R.conj (dm : ∀ x y, dg (x * y) = dg y * dg x) (dr : ∀ b, dg (ρ b) = ρ (star b)) {γ D : Γ} {k : H}
    (r : R ρ dg φ Ψ γ D k) (b : Γ) : R ρ dg φ Ψ (b * γ * b⁻¹) (b * D * b⁻¹) (ρ b * k * (ρ b)⁻¹) := by
  have cc : ∀ c, c * (b * γ * b⁻¹) = b * γ * b⁻¹ * c → b⁻¹ * c * b * γ = γ * (b⁻¹ * c * b) := fun c h => by
    calc _ = b⁻¹ * (c * (b * γ * b⁻¹)) * b := by group
      _ = _ := by rw [h]; group
  have uu : ∀ u, star (b * γ * b⁻¹) * u * (b * γ * b⁻¹) = u →
      star γ * (star b * u * b) * γ = star b * u * b := fun u h => by
    simp only [star_mul, star_inv] at h
    calc _ = star b * ((star b)⁻¹ * (star γ * star b) * u * (b * γ * b⁻¹)) * b := by group
      _ = _ := by rw [h]
  refine ⟨fun c h => ?_, fun c h => ?_, fun u h => ?_, fun h h1 h2 x => ?_⟩
  · calc _ = b * (b⁻¹ * c * b * D) * b⁻¹ := by group
      _ = _ := by rw [r.c1 _ (cc c h)]; group
  · calc _ = ρ b * (ρ (b⁻¹ * c * b) * k) * (ρ b)⁻¹ := by simp only [map_mul, map_inv]; group
      _ = _ := by rw [r.c2 _ (cc c h)]; simp only [map_mul, map_inv]; group
  · simp only [star_mul, star_inv]
    calc _ = (star b)⁻¹ * (star D * (star b * u * b) * γ) * b⁻¹ := by group
      _ = _ := by rw [r.tw _ (uu u h)]; group
  · have := r.ev (star b * h * b) (by simp [star_mul, h1, mul_assoc]) (uu h h2) ((ρ b)⁻¹ * x)
    simp only [← map_inv, dm, dr, map_mul, star_inv] at this ⊢
    simp only [map_inv] at this ⊢
    convert this using 2 <;> group

noncomputable def eqv (D : Γ → Γ) (k : Γ → H) (r : ∀ γ, R ρ dg φ Ψ γ (D γ) (k γ)) : P Γ ≃ Γ :=
  Equiv.ofBijective (fun p => p.1.1 * D p.1.2) (by
    have key : ∀ p : P Γ, (star (p.1.1 * D p.1.2))⁻¹ * (p.1.1 * D p.1.2) = p.1.2 := fun p => by
      rw [← (r _).tw _ p.2.2]
      nth_rw 1 [(r _).tw _ p.2.2]
      rw [star_mul, p.2.1]; group
    refine ⟨fun p q h => ?_, fun δ => ?_⟩
    · have h' : p.1.1 * D p.1.2 = q.1.1 * D q.1.2 := h
      have e : p.1.2 = q.1.2 := by rw [← key p, ← key q, h']
      rw [e] at h'
      exact Subtype.ext (Prod.ext (mul_right_cancel h') e)
    · set γ := (star δ)⁻¹ * δ with hγ
      have h1 : star γ * δ * γ = δ := by simp [hγ, star_mul, mul_assoc]
      have h2 := (r γ).tw δ h1
      have h3 := (r γ).c1 γ rfl
      have h4 : star δ = δ * γ⁻¹ := by
        have : star δ * γ = δ := by simp [hγ]
        rw [eq_mul_inv_iff_mul_eq, this]
      have h5 : star (D γ) = δ * D γ * γ⁻¹ * δ⁻¹ := by rw [← h2]; group
      have h6 : star γ = δ * γ⁻¹ * δ⁻¹ := by rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, h1]
      refine ⟨⟨(δ * (D γ)⁻¹, γ), ?_, ?_⟩, by simp⟩
      · simp only [star_mul, star_inv, h4, h5]
        calc _ = δ * ((γ * D γ) * (D γ)⁻¹ * (D γ)⁻¹ * γ⁻¹) := by group
          _ = δ * (D γ * γ * (D γ)⁻¹ * (D γ)⁻¹ * γ⁻¹) := by rw [h3]
          _ = δ * (D γ * γ * (D γ)⁻¹ * (γ * D γ)⁻¹) := by group
          _ = δ * ((γ * D γ) * (D γ)⁻¹ * (D γ * γ)⁻¹) := by rw [h3]
          _ = _ := by group
      · simp only [h6]
        calc _ = δ * (D γ * γ)⁻¹ * γ := by group
          _ = _ := by rw [← h3]; group)

theorem abs_eq [Countable Γ] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsMulLeftInvariant] (dm : ∀ x y, dg (x * y) = dg y * dg x)
    (dr : ∀ b, dg (ρ b) = ρ (star b)) (cd : Continuous dg) (cφ : Continuous φ)
    (ex : ∀ γ, ∃ D k, R ρ dg φ Ψ γ D k) {D : Set H} (hm : MeasurableSet D)
    (hD : letI := act ρ; IsFundamentalDomain Γ D μ) (hf : ∫⁻ x in D, ∑' δ, ‖φ (dg x * ρ δ * x)‖ₑ ∂μ < ⊤) :
    ∫⁻ x in D, ∑' p : P Γ, ‖Ψ (dg x * ρ p.1.1 * x) (x⁻¹ * ρ p.1.2 * x)‖ₑ ∂μ < ⊤ ∧
    ∫ x in D, ∑' δ, φ (dg x * ρ δ * x) ∂μ =
      ∫ x in D, ∑' p : P Γ, Ψ (dg x * ρ p.1.1 * x) (x⁻¹ * ρ p.1.2 * x) ∂μ := by
  obtain ⟨c, hc, ce⟩ := @equivChoice Γ Γ (Γ × H) _ cY (cZ ρ) (fun γ z => R ρ dg φ Ψ γ z.1 z.2)
    (fun γ => let ⟨D, k, h⟩ := ex γ; ⟨(D, k), h⟩) (fun g γ z h => h.conj dm dr g) fun g γ z h e => by
      have e' : g * γ = γ * g := mul_inv_eq_iff_eq_mul.1 e
      exact Prod.ext (mul_inv_eq_iff_eq_mul.2 (h.c1 g e')) (mul_inv_eq_iff_eq_mul.2 (h.c2 g e'))
  have c1 : ∀ g γ : Γ, (c (g * γ * g⁻¹)).1 = g * (c γ).1 * g⁻¹ := fun g γ => congrArg Prod.fst (ce g γ)
  have c2 : ∀ g γ : Γ, (c (g * γ * g⁻¹)).2 = ρ g * (c γ).2 * (ρ g)⁻¹ := fun g γ => congrArg Prod.snd (ce g γ)
  letI := act ρ
  have sm : ∀ (g : Γ) (y : H), g • y = ρ g * y := fun _ _ => rfl
  haveI : MeasurableConstSMul Γ H := ⟨fun g => measurable_const_mul (ρ g)⟩
  haveI : SMulInvariantMeasure Γ H μ := ⟨fun g s _ => measure_preimage_mul μ (ρ g) s⟩
  haveI : Countable (P Γ) := inferInstanceAs (Countable (Subtype _))
  have M := meas_lemma hm hD (fun p : P Γ => MeasurableEquiv.mulLeft (c p.1.2).2)
    (fun p => measurePreserving_mul_left μ _) (fun g p y => by simp only [sm, smul_val, c2]; simp [mul_assoc])
    (fun p y => φ (dg y * ρ (p.1.1 * (c p.1.2).1) * y)) (fun p => Continuous.measurable (by fun_prop))
    fun g p y => by
      simp only [sm, smul_val, c1, dm, dr, map_mul, map_inv]
      congr 1; group
  have ev : ∀ (p : P Γ) y, φ (dg ((c p.1.2).2 * y) * ρ (p.1.1 * (c p.1.2).1) * ((c p.1.2).2 * y)) = _ :=
    fun p y => (hc _).ev _ p.2.1 p.2.2 y
  let e := eqv (fun γ => (c γ).1) (fun γ => (c γ).2) hc
  have s1 : ∀ y, ∑' p : P Γ, ‖φ (dg y * ρ (p.1.1 * (c p.1.2).1) * y)‖ₑ = _ :=
    fun y => e.tsum_eq fun δ => ‖φ (dg y * ρ δ * y)‖ₑ
  have s2 : ∀ y, ∑' p : P Γ, φ (dg y * ρ (p.1.1 * (c p.1.2).1) * y) = _ :=
    fun y => e.tsum_eq fun δ => φ (dg y * ρ δ * y)
  simp only [MeasurableEquiv.coe_mulLeft, ev, s1, s2] at M
  exact ⟨M.1 ▸ hf, M.2 hf⟩
end
end UnitaryTraceComparison.G1
end
section

open MeasureTheory Set Function
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.G1
theorem hasSum_int {X H : Type} [Countable X] [MeasurableSpace H] {μ : Measure H} {F : X → H → ℂ}
    (mF : ∀ x, Measurable (F x)) (hf : ∫⁻ y, ∑' x, ‖F x y‖ₑ ∂μ < ⊤) :
    HasSum (fun x => ∫ y, F x y ∂μ) (∫ y, ∑' x, F x y ∂μ) := by
  rw [lintegral_tsum fun x => (mF x).enorm.aemeasurable] at hf
  rw [integral_tsum (fun x => (mF x).aestronglyMeasurable) hf.ne]
  exact (Summable.of_enorm (ne_top_of_le_ne_top hf.ne
    (ENNReal.tsum_le_tsum fun x => enorm_integral_le_lintegral_enorm _))).hasSum
section
variable {Γ H : Type} [Group Γ] [StarMul Γ] [Group H] {ρ : Γ →* H} {dg : H → H} {φ : H → ℂ} {Ψ : H → H → ℂ}
  [Countable Γ] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure H} [μ.IsMulLeftInvariant] {z : H} {D : Set H}

def al (z : H) (D : Set H) : Set H := ⋃ k : ℤ, (fun x => z ^ k * x) '' D
theorem img_meas (hm : MeasurableSet D) (g : H) : MeasurableSet ((fun x => g * x) '' D) :=
  (measurableEmbedding_mulLeft g).measurableSet_image.2 hm
theorem disj {Λ : Subgroup H} (hD : IsFundamentalDomain Λ D μ) {a b : H} (ha : a ∈ Λ) (hb : b ∈ Λ) (h : a ≠ b) :
    AEDisjoint μ ((fun x => a * x) '' D) ((fun x => b * x) '' D) :=
  hD.aedisjoint (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) fun e => h (congrArg Subtype.val e)

theorem unfold {X : Type} [Countable X] (hm : MeasurableSet D)
    (hd : Pairwise (AEDisjoint μ on fun k : ℤ => (fun x => z ^ k * x) '' D)) {F : X → H → ℂ}
    (mF : ∀ x, Measurable (F x)) (hf : ∫⁻ y in D, ∑' p : X × ℤ, ‖F p.1 (z ^ p.2 * y)‖ₑ ∂μ < ⊤) :
    ∫⁻ y in al z D, ∑' x, ‖F x y‖ₑ ∂μ < ⊤ ∧
    ∫ y in al z D, ∑' x, F x y ∂μ = ∫ y in D, ∑' p : X × ℤ, F p.1 (z ^ p.2 * y) ∂μ := by
  have mF' : ∀ p : X × ℤ, Measurable fun y => F p.1 (z ^ p.2 * y) :=
    fun p => (mF p.1).comp (measurable_const_mul _)
  have nm := fun k : ℤ => (img_meas hm (z ^ k)).nullMeasurableSet (μ := μ)
  have h1 : ∫⁻ y in al z D, ∑' x, ‖F x y‖ₑ ∂μ < ⊤ := by
    rw [lintegral_tsum fun x => (mF' x).enorm.aemeasurable, ENNReal.tsum_prod'] at hf
    rw [lintegral_tsum fun x => (mF x).enorm.aemeasurable]
    convert hf using 3 with x
    rw [al, lintegral_iUnion₀ nm hd]
    refine tsum_congr fun k => ?_
    exact ((measurePreserving_mul_left μ _).setLIntegral_comp_emb (measurableEmbedding_mulLeft _) _ _).symm
  refine ⟨h1, ((hasSum_int mF' hf).prod_fiberwise fun x => ?_).unique (hasSum_int mF h1) |>.symm⟩
  have : IntegrableOn (F x) (al z D) μ := ⟨(mF x).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun y => ENNReal.le_tsum (f := fun x => ‖F x y‖ₑ) x) h1⟩
  have e : ∀ k : ℤ, ∫ y in (fun x => z ^ k * x) '' D, F x y ∂μ = _ := fun k =>
    (measurePreserving_mul_left μ _).setIntegral_image_emb (measurableEmbedding_mulLeft _) (F x) D
  simpa only [e, al] using hasSum_integral_iUnion_ae nm hd this

theorem mem_sup' (zc : ∀ x, z * x = x * z) {g : H} (hg : g ∈ ρ.range ⊔ Subgroup.zpowers z) :
    ∃ b, ∃ k : ℤ, g = ρ b * z ^ k := by
  haveI : (Subgroup.zpowers z).Normal := ⟨fun n ⟨k, hk⟩ g => ⟨k, by
    have : Commute g n := hk ▸ Commute.zpow_right (zc g).symm k
    simp only at hk ⊢
    rw [this.eq, hk]; group⟩⟩
  obtain ⟨_, ⟨b, rfl⟩, _, ⟨k, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  exact ⟨b, k, rfl⟩
theorem mem_sup'' (b : Γ) (k : ℤ) : ρ b * z ^ k ∈ ρ.range ⊔ Subgroup.zpowers z :=
  Subgroup.mul_mem_sup ⟨b, rfl⟩ ⟨k, rfl⟩
theorem eq_of_mul_zpow_eq_mul_zpow (inj : ∀ b (k : ℤ), ρ b = z ^ k → b = 1 ∧ k = 0) {b b' : Γ} {k k' : ℤ}
    (h : ρ b * z ^ k = ρ b' * z ^ k') : b = b' ∧ k = k' := by
  have := inj (b'⁻¹ * b) (k' - k) (by
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, zpow_sub, ← mul_assoc, ← h]; group)
  exact ⟨(inv_mul_eq_one.1 this.1).symm, by omega⟩

theorem fd_all (zc : ∀ x, z * x = x * z) (inj : ∀ b (k : ℤ), ρ b = z ^ k → b = 1 ∧ k = 0)
    (hm : MeasurableSet D) (hD : IsFundamentalDomain (ρ.range ⊔ Subgroup.zpowers z : Subgroup H) D μ) :
    letI := act ρ; IsFundamentalDomain Γ (al z D) μ := by
  letI := act ρ
  refine ⟨(MeasurableSet.iUnion fun k => img_meas hm _).nullMeasurableSet, ?_, fun a b hab => ?_⟩
  · filter_upwards [hD.ae_covers] with x ⟨g, hg⟩
    obtain ⟨b, k, e⟩ := mem_sup' zc g.2
    refine ⟨b, mem_iUnion.2 ⟨-k, _, hg, ?_⟩⟩
    show z ^ (-k) * (g.1 * x) = ρ b * x
    rw [e, (Commute.zpow_right (zc (ρ b)).symm k).eq]; group
  · have : ∀ a : Γ, (fun x => a • x) '' al z D = ⋃ k : ℤ, (fun x => (ρ a * z ^ k) * x) '' D := fun a => by
      rw [al, image_iUnion]; simp only [image_image, mul_assoc]; rfl
    show AEDisjoint μ ((fun x => a • x) '' al z D) ((fun x => b • x) '' al z D)
    rw [this, this, AEDisjoint.iUnion_left_iff]
    intro k
    rw [AEDisjoint.iUnion_right_iff]
    exact fun l => disj hD (mem_sup'' _ _) (mem_sup'' _ _) fun e => hab (eq_of_mul_zpow_eq_mul_zpow inj e).1

theorem abs_main (dm : ∀ x y, dg (x * y) = dg y * dg x)
    (dr : ∀ b, dg (ρ b) = ρ (star b)) (cd : Continuous dg) (cφ : Continuous φ)
    (ex : ∀ γ, ∃ D k, R ρ dg φ Ψ γ D k) {w : H} (wc : ∀ x, w * x = x * w) (dw : dg w = w) (ww : w * w = z)
    (inj : ∀ b (k : ℤ), ρ b = z ^ k → b = 1 ∧ k = 0)
    (hm : MeasurableSet D) (hD : IsFundamentalDomain (ρ.range ⊔ Subgroup.zpowers z : Subgroup H) D μ)
    (hf : ∫⁻ x in D, ∑' δ : (ρ.range ⊔ Subgroup.zpowers z : Subgroup H), ‖φ (dg x * δ * x)‖ₑ ∂μ < ⊤) :
    ∫⁻ x in al z D, ∑' p : P Γ, ‖Ψ (dg x * ρ p.1.1 * x) (x⁻¹ * ρ p.1.2 * x)‖ₑ ∂μ < ⊤ ∧
    ∫ x in D, ∑' δ : (ρ.range ⊔ Subgroup.zpowers z : Subgroup H), φ (dg x * δ * x) ∂μ =
      2 * ∫ x in al z D, ∑' p : P Γ, Ψ (dg x * ρ p.1.1 * x) (x⁻¹ * ρ p.1.2 * x) ∂μ := by
  have cw : ∀ x, Commute w x := wc
  have zc : ∀ x, Commute z x := fun x => ww ▸ (cw x).mul_left (cw x)
  have d1 : dg 1 = 1 := by simpa using dr 1
  have di : ∀ x, dg x⁻¹ = (dg x)⁻¹ := fun x => eq_inv_of_mul_eq_one_left (by rw [← dm]; simp [d1])
  have dz : ∀ k : ℤ, dg (z ^ k) = z ^ k := fun k => by
    have : dg z = z := by rw [← ww, dm, dw]
    induction k using Int.induction_on with
    | zero => simpa using d1
    | succ i h => rw [zpow_add_one, dm, h, this, (zc _).eq]
    | pred i h => rw [zpow_sub_one, dm, h, di, this, (zc _).inv_left.eq]
  have hd : Pairwise (AEDisjoint μ on fun k : ℤ => (fun x => z ^ k * x) '' D) := fun k l h =>
    disj hD (Subgroup.mem_sup_right ⟨k, rfl⟩) (Subgroup.mem_sup_right ⟨l, rfl⟩) fun e =>
      h (eq_of_mul_zpow_eq_mul_zpow inj (b := 1) (b' := 1) (by simpa using e)).2
  let Λ : Subgroup H := ρ.range ⊔ Subgroup.zpowers z
  let j : ℤ → Γ × ℤ → Λ := fun ε p => ⟨ρ p.1 * z ^ (2 * p.2 + ε), mem_sup'' _ _⟩
  have ji : ∀ ε, Injective (j ε) := fun ε p q h => by
    have := eq_of_mul_zpow_eq_mul_zpow inj (congrArg Subtype.val h)
    exact Prod.ext this.1 (by omega)
  have hj : ∀ ε p y, dg y * (j ε p : H) * y = z ^ ε * (dg (z ^ p.2 * y) * ρ p.1 * (z ^ p.2 * y)) := by
    intro ε p y
    have c : ∀ (k : ℤ) x, z ^ k * x = x * z ^ k := fun k x => (zc x).zpow_left k
    simp only [j, dm, dz]
    calc _ = dg y * (ρ p.1 * z ^ ε) * z ^ p.2 * z ^ p.2 * y := by group
      _ = (dg y * z ^ ε) * (ρ p.1 * z ^ p.2) * z ^ p.2 * y := by rw [← c ε (ρ p.1)]; group
      _ = _ := by rw [← c ε (dg y), ← c p.2 (ρ p.1)]; group
  have mm : ∀ δ : H, Measurable fun y => φ (dg y * δ * y) := fun δ => Continuous.measurable (by fun_prop)
  have fin : ∀ ε, ∫⁻ x in D, ∑' p, ‖φ (dg x * j ε p * x)‖ₑ ∂μ < ⊤ := fun ε =>
    lt_of_le_of_lt (lintegral_mono fun y =>
      ENNReal.tsum_comp_le_tsum_of_injective (ji ε) fun δ => ‖φ (dg y * δ * y)‖ₑ) hf
  have hm' : MeasurableSet (al z D) := MeasurableSet.iUnion fun k => img_meas hm _
  have key : ∀ ε : ℤ, (∀ γ, ∃ D k, R ρ dg (fun y => φ (z ^ ε * y)) Ψ γ D k) → _ ∧
      ∫ x in D, ∑' p, φ (dg x * j ε p * x) ∂μ = _ := fun ε ex => by
    have U := unfold hm hd (F := fun b y => φ (z ^ ε * (dg y * ρ b * y)))
      (fun b => Continuous.measurable (by fun_prop)) (by simpa only [hj] using fin ε)
    have A := abs_eq dm dr cd (by fun_prop) ex hm' (fd_all zc inj hm hD) U.1
    exact ⟨A.1, by simpa only [hj] using U.2.symm.trans A.2⟩
  have k0 := key 0 (by simpa using ex)
  have k1 := key 1 fun γ => by
    obtain ⟨D, k, r⟩ := ex γ
    refine ⟨D, w⁻¹ * k, r.c1, fun c h => ?_, r.tw, fun h h1 h2 x => ?_⟩
    · rw [← mul_assoc, ← (cw _).inv_left.eq, mul_assoc, r.c2 c h, mul_assoc]
    · rw [← r.ev h h1 h2 x, mul_assoc w⁻¹, dm, di, dw, zpow_one, ← ww]
      congr 1
      generalize dg (k * x) = a
      generalize ρ (h * D) = b, k * x = c
      rw [← (cw a).inv_left.eq, ← mul_assoc _ w⁻¹ c, ← (cw _).inv_left.eq]; group
  refine ⟨k0.1, ?_⟩
  let e : (Γ × ℤ) ⊕ (Γ × ℤ) ≃ Λ := Equiv.ofBijective (Sum.elim (j 0) (j 1)) ⟨by
    rintro (p | p) (q | q) h
    · rw [ji 0 h]
    · have := (eq_of_mul_zpow_eq_mul_zpow inj (congrArg Subtype.val h)).2; omega
    · have := (eq_of_mul_zpow_eq_mul_zpow inj (congrArg Subtype.val h)).2; omega
    · rw [ji 1 h], fun g => by
    obtain ⟨b, k, e⟩ := mem_sup' zc g.2
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · exact ⟨.inl (b, k / 2), Subtype.ext (by rw [e]; simp only [Sum.elim_inl, j]; congr 2; omega)⟩
    · exact ⟨.inr (b, k / 2), Subtype.ext (by rw [e]; simp only [Sum.elim_inr, j]; congr 2; omega)⟩⟩
  haveI : Countable Λ := e.symm.injective.countable
  have S := e.hasSum_iff.2 (hasSum_int (fun δ : Λ => mm δ) hf)
  have S' := HasSum.sum (f := (fun δ : Λ => ∫ y in D, φ (dg y * δ * y) ∂μ) ∘ e)
    (hasSum_int (fun p => mm (j 0 p)) (fin 0)) (hasSum_int (fun p => mm (j 1 p)) (fin 1))
  rw [S.unique S', two_mul]
  exact congrArg₂ _ k0.2 k1.2
end
end UnitaryTraceComparison.G1
end
