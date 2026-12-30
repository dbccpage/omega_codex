import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.TopologicalMarkings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology Markings
open scoped unitInterval

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] [IsAlgClosed k] [CharZero k]

set_option linter.unusedSectionVars false

namespace Family

variable (k Ω) in
def constants : k →+* Ω := (algebraMap k[X] Ω).comp C

theorem variable_notMem : algebraMap k[X] Ω X ∉ Set.range (constants k Ω) :=
  fun ⟨x, h⟩ => X_ne_C x (Markings.algebraMap_injective h.symm)

theorem eval_variable (p : k[X]) : (p.map (constants k Ω)).eval (algebraMap k[X] Ω X) = algebraMap _ _ p := by
  rw [eval_map, constants, ← hom_eval₂, eval₂_C_X]

theorem isAlgebraic : Algebra.IsAlgebraic k[X] Ω :=
  (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc k)).2 inferInstance

variable (k Ω) in
theorem isFractionRing : IsFractionRing (integralClosure k[X] Ω) Ω :=
  have := isAlgebraic (k := k) (Ω := Ω)
  integralClosure.isFractionRing_of_algebraic fun _ => (map_eq_zero_iff _ Markings.algebraMap_injective).1

theorem exists_embedding (p : Point k Ω) (h : p.coord ∉ Set.range p.const) :
    ∃ j : Ω →+* ℂ, ∀ f : integralClosure k[X] Ω, j f = p.hom f := by
  have := isFractionRing k Ω
  have : Injective p.hom := (RingHom.injective_iff_ker_eq_bot _).2 <| Ideal.eq_bot_of_under_eq_bot (R := k[X]) <|
    eq_bot_iff.2 fun f hf => by_contra fun h₀ => h <| (IsAlgClosed.splits f).mem_range_of_isRoot h₀ <|
      (eval_map ..).trans ((p.hom_algebraMap f).symm.trans hf)
  exact ⟨IsFractionRing.lift this, IsFractionRing.lift_algebraMap this⟩

variable (Ω) in
theorem exists_extension [Countable k] (j : k →+* ℂ) : ∃ j' : Ω →+* ℂ, j'.comp (constants k Ω) = j := by
  obtain ⟨z, hz⟩ := ((Set.countable_range j).dense_compl ℂ).nonempty
  obtain ⟨p, rfl, rfl⟩ := exists_point Ω j z
  exact (exists_embedding p hz).imp fun _ h => RingHom.ext fun x => h (algebraMap k[X] _ (C x))

theorem dense_paths [Countable k] (j : Ω →+* ℂ) : Dense {γ : Ω ≃ₐ[RatFunc k] Ω | ∃ js : ℝ → Ω →+* ℂ,
    (∀ x, Continuous (js · x)) ∧ js 0 = j ∧ js 1 = j.comp γ.toRingEquiv ∧
      ∀ s x, js s (constants k Ω x) = j (constants k Ω x)} := by
  have := isFractionRing k Ω
  let p : Point k Ω := ⟨j.comp (algebraMap _ _)⟩
  refine (dense_monodromy (Set.countable_range p.const) p
    fun ⟨x, h⟩ => variable_notMem ⟨x, j.injective h⟩).mono fun γ H => ?_
  obtain ⟨P, hP⟩ := Joins.smul γ⁻¹ H
  have hP (s) : (P.extend s).const = p.const ∧ (P.extend s).coord ∉ Set.range p.const := hP _
  choose js hjs using fun s => exists_embedding (P.extend s) ((hP s).1 ▸ (hP s).2)
  refine ⟨js, fun x => ?_, ?_, ?_, fun s x => (hjs s (algebraMap k[X] _ (C x))).trans congr($((hP s).1) x)⟩
  · obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (integralClosure k[X] Ω) x
    have hc (f) : Continuous (js · (algebraMap (integralClosure k[X] Ω) Ω f)) :=
      ((Point.continuous_hom f).comp P.continuous_extend).congr fun s => (hjs s f).symm
    simpa using (hc f).div₀ (hc g) (by simp [nonZeroDivisors.ne_zero hg])
  all_goals exact IsFractionRing.ringHom_ext (A := integralClosure k[X] Ω) fun f => (hjs _ f).trans (by simp [p])

variable {r : ℕ} {S : Fin r → k}

variable (Ω S) in
def withGeneric : Fin (r + 1) → Ω := Fin.snoc (constants k Ω ∘ S) (algebraMap k[X] Ω X)

theorem apply_withGeneric (γ : Ω ≃ₐ[RatFunc k] Ω) : ∀ i, γ (withGeneric Ω S i) = withGeneric Ω S i := by
  simp [Fin.forall_fin_succ', withGeneric, constants]

variable [IsAlgClosed Ω] [CharZero Ω] {Ω' : Type} [Field Ω'] [Algebra (Ω)[X] Ω'] [Algebra (RatFunc Ω) Ω']
  [IsScalarTower (Ω)[X] (RatFunc Ω) Ω'] [IsAlgClosure (RatFunc Ω) Ω'] [RiemannLine] {j : Ω →+* ℂ} {J : Ω →+* Ω'}
  {μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* ProSurface 0 (r + 1)} {ν : (Ω' ≃ₐ[RatFunc Ω] Ω') →ₜ* ProSurface 0 (r + 1 + 1)}
  {β : Aut (ProSurface 0 (r + 1 + 1))} {E : Ω' ≃+* Ω'} {γ : Ω ≃ₐ[RatFunc k] Ω}

variable (j J S μ ν) in
structure Compatible : Prop where
  semilinear : Semilinear (constants k Ω) J
  base : IsTopological (j.comp (constants k Ω)) S μ
  fibre : IsTopological j (withGeneric Ω S) ν
  fill : (hat fillLast).comp ν = μ.comp semilinear.restrict

variable (Ω') in
theorem exists_compatible (T : IsTopological (j.comp (constants k Ω)) S μ) :
    ∃ (J : Ω →+* Ω') (ν : _), Compatible S j J μ ν := by
  obtain ⟨J, hJ⟩ := exists_semilinear Ω Ω' (constants k Ω)
  have hS : Injective (withGeneric Ω S) := Fin.snoc_injective_of_injective
    ((constants k Ω).injective.comp T.injective) fun ⟨i, h⟩ => variable_notMem ⟨S i, h⟩
  obtain ⟨ν, p, hν, B⟩ := exists_isBetti Ω' j (Nat.le_succ_of_le T.two_le) hS
  have T' : IsTopological j (withGeneric Ω S) ν := ⟨Nat.le_succ_of_le T.two_le, hS, hν, p, B⟩
  have filled := T'.fill T.two_le r.le_succ
  rw [show withGeneric Ω S ∘ Fin.castLE r.le_succ = constants k Ω ∘ S from Fin.snoc_comp_castSucc] at filled
  obtain ⟨f, hf, d, e⟩ := filled.compare (T.comp_restrict hJ)
  obtain ⟨f', hfill, last, hf'⟩ := exists_lift_mappingClass f 1 hf
  obtain ⟨d, rfl⟩ := hat_surjective (fill_surjective ((r + 1).le_add_right 1)) d
  have : ∀ x, hat fillLast (hatAut f' x) = hatAut f (hat fillLast x) := Completion.ext (by simp [hfill])
  exact ⟨J, _, hJ, T, T'.change (f := f') (Fin.lastCases (by rw [last]) hf') d, e ▸ by ext; simp [this]⟩

namespace Compatible
variable (H : Compatible S j J μ ν)
include H

theorem hyperbolic : 2 < 2 * 0 + (r + 1) := by have := H.base.two_le; omega

theorem fill_apply {τ e α e'} (hα : Acts μ τ e α) (hβ : Acts ν e' E β) (h : ∀ x, E (J x) = J (e x)) :
    ∀ y, hat fillLast (β y) = α (hat fillLast y) :=
  (hβ.comp_iff H.fibre.marking.surjective _ _).1 (H.fill ▸ hα.comp_restrict H.semilinear hβ.semilinear h)

theorem exists_restriction (hβ : Acts ν γ.toRingEquiv E β) :
    ∃ δ : Ω ≃ₐ[RatFunc k] Ω, ∀ x, E (J x) = J (δ x) :=
  H.semilinear.exists_eq (J' := (E : Ω' →+* Ω').comp J) fun p => by
    rw [RingHom.comp_apply, H.semilinear, hβ.semilinear]
    exact congrArg _ (by ext; simp [constants])

theorem exists_acts (γ : Ω ≃ₐ[RatFunc k] Ω) : ∃ E β, Acts ν γ.toRingEquiv E β :=
  (exists_semilinear_equiv Ω' γ.toRingEquiv).imp fun _ h =>
    (H.fibre.exists_acts h fun i => ⟨i, (apply_withGeneric γ i).symm⟩).imp fun _ => And.left

theorem mem_pushes_of_path (hβ : Acts ν γ.toRingEquiv E β) {js : ℝ → Ω →+* ℂ}
    (hj : ∀ x, Continuous (js · x)) (h₀ : js 0 = j) (h₁ : js 1 = j.comp γ.toRingEquiv)
    (hk : ∀ s x, js s (constants k Ω x) = j (constants k Ω x)) : β ∈ pushes 0 (r + 1) := by
  obtain ⟨p, B⟩ := H.fibre.betti
  have T := IsTopological.comp_restrict (j' := j) { H.fibre with
    betti := h₁ ▸ IsBetti.deform (h₀ ▸ B) (.of_isMarking H.fibre.marking) H.fibre.injective hj
      (.last r) (by simp [Fin.forall_fin_succ', withGeneric, hk]) } hβ.semilinear
  rw [show (γ.toRingEquiv : Ω →+* Ω) ∘ withGeneric Ω S = _ from funext (apply_withGeneric γ)] at T
  obtain ⟨f, hf, d, e⟩ := T.compare H.fibre
  obtain rfl : β = inn d * hatAut f :=
    Aut.ext (T.marking.surjective.forall.2 fun δ => (hβ.restrict δ).trans congr($e δ))
  obtain ⟨δ, hδ⟩ := H.exists_restriction hβ
  obtain ⟨_, -, step⟩ := exists_isStep_hatAut f 1 rfl hf
  refine mul_mem (innerAut_mem_braids _ d) (IsStep.mem_pushes H.hyperbolic (γ := (hat fillLast d)⁻¹ * μ δ)
    { step with fill_apply := fun x => ?_ })
  rw [map_mul, Aut.mul_apply, ← H.fill_apply (acts_innerAut δ) hβ hδ]
  simp [mul_assoc]

theorem exists_diagonal (d : ProSurface 0 (r + 1)) : ∃ (γ : Ω ≃ₐ[RatFunc k] Ω) (E β : _),
    Acts ν γ.toRingEquiv E β ∧ β '' inertia 0 (.last (r + 1)) = inertia 0 (.last (r + 1)) ∧
      ∀ y, hat fillLast (β y) = inn d (hat fillLast y) := by
  obtain ⟨V, hV, image⟩ : ∃ V : ValuationSubring Ω', LiesOver V (some (algebraMap k[X] Ω X)) ∧
      ν '' inertiaAt Ω V = inertia 0 (.last (r + 1)) := by
    obtain ⟨V, hV⟩ := exists_liesOver (Ω := Ω') (some (algebraMap k[X] Ω X))
    obtain ⟨δ, hδ⟩ := H.fibre.marking.surjective.exists.1
      (H.fibre.marking.cusp (.last _) V (by simpa [withInfinity, withGeneric] using hV))
    exact ⟨_, hV.smul δ⁻¹, by simpa [inertiaAt_smul, Set.image_image, mul_assoc] using congr(inn (ν δ)⁻¹ '' $hδ)⟩
  obtain ⟨P, hP, stabiliser⟩ := hV.exists_point
  obtain ⟨ε, hε⟩ := exists_smul_of_eq (algebraMap (integralClosure k[X] Ω) Ω) (P.comp (onIntegral H.semilinear))
    (by simp [hP, eval_variable])
  obtain ⟨δ, rfl⟩ := H.base.marking.surjective d
  obtain ⟨γ, hγ⟩ := mul_right_surjective ε (ε * δ)
  obtain ⟨E, β, hβ, hE⟩ : ∃ E β, ∃ hβ : Acts ν γ.toRingEquiv E β, ∀ f, γ (P f) = P (onIntegral hβ.semilinear f) := by
    obtain ⟨E, β, hβ⟩ := H.exists_acts γ
    obtain ⟨w, hw⟩ := exists_smul_of_eq (P.comp (onIntegral hβ.semilinear)) ((γ.toRingEquiv : Ω →+* Ω).comp P)
      fun p => by simpa [hP] using eval_map_apply (p := p) (γ.toRingEquiv : Ω →+* Ω) (algebraMap k[X] Ω X)
    exact ⟨_, _, hβ.mul (acts_innerAut w), hw⟩
  refine ⟨γ, E, β, hβ, ?_, ?_⟩
  · have onto : Surjective (onIntegral hβ.semilinear) :=
      fun f => ⟨onIntegral hβ.inv.semilinear f, Subtype.ext (E.apply_symm_apply _)⟩
    have : hβ.semilinear.restrict ⁻¹' inertiaAt Ω V = inertiaAt Ω V := by
      rw [stabiliser]
      refine Set.ext fun w => .trans (forall_congr' fun f => ?_) onto.forall.symm
      rw [← onIntegral_smul, ← hE, ← hE, γ.injective.eq_iff]
    rw [← image]
    conv_lhs => rw [← hβ.semilinear.restrict_surjective.image_preimage (inertiaAt Ω V), this]
    simp only [Set.image_image, hβ.restrict]
  · obtain ⟨δ', hδ⟩ := H.exists_restriction hβ
    have := isFractionRing k Ω
    have : (δ : Ω →+* Ω) = δ' := IsFractionRing.ringHom_ext (A := integralClosure k[X] Ω) fun f =>
      ε.injective <| congr($hγ f).symm.trans <| (congrArg γ (hε f).symm).trans <| (hE _).trans <|
        (congrArg P (Subtype.ext (hδ f))).trans (hε (δ' • f))
    exact H.fill_apply (acts_innerAut δ) hβ fun x => (hδ x).trans congr(J ($this x)).symm

variable [Countable k]

theorem mem_pushes (hβ : Acts ν γ.toRingEquiv E β) : β ∈ pushes 0 (r + 1) := by
  obtain ⟨U, hU, lim⟩ := mem_closure_iff_ultrafilter.1 (dense_paths j γ)
  choose Es βs h using H.exists_acts
  obtain ⟨β', hlim⟩ : ∃ β', Tendsto βs U (𝓝 β') := ⟨_, (U.map βs).le_nhds_lim⟩
  obtain ⟨_, hβ'⟩ := Acts.limit (τ := γ.toRingEquiv) U h (fun x => lim (eventually_apply_eq γ x)) hlim
  obtain ⟨d, rfl⟩ := outer_eq_outer.1 (hβ'.outer_eq hβ H.fibre.marking.surjective)
  exact mul_mem (innerAut_mem_braids _ d) <| (Subgroup.isClosed_topologicalClosure _).mem_of_tendsto hlim <|
    mem_of_superset hU fun δ ⟨_, hj, h₀, h₁, hk⟩ => H.mem_pushes_of_path (h δ) hj h₀ h₁ hk

theorem mem_pushes_iff : β ∈ pushes 0 (r + 1) ↔ ∃ (γ : Ω ≃ₐ[RatFunc k] Ω) (E : _), Acts ν γ.toRingEquiv E β := by
  refine ⟨fun hβ => ?_, fun ⟨_, _, h⟩ => H.mem_pushes h⟩
  obtain ⟨w, hw⟩ := keepsCusps_of_mem_braids hβ (.last _)
  have h₁ := mul_mem (inv_mem hβ) (innerAut_mem_braids _ w)
  obtain ⟨d, hd⟩ := fill_of_mem_braids h₁
  obtain ⟨γ, E, β', h, hc, hfill⟩ := H.exists_diagonal d⁻¹
  have h₂ := mul_mem h₁ (H.mem_pushes h)
  obtain ⟨x, -, hx⟩ := eq_innerAut_of_fillLast_eq H.hyperbolic (fun p hp => mul_mem (mul_mem h₂ hp) (inv_mem h₂))
    (show ⇑β⁻¹ ∘ inn w ∘ β' '' _ = _ by rw [Set.image_comp, Set.image_comp, hc, ← hw]; simp [Set.image_image])
    fun x => by rw [Aut.mul_apply, hd, hfill]; simp [mul_assoc]
  exact ⟨γ, h.congr H.fibre.marking.surjective (by simpa [inv_mul_eq_one] using congrArg outer hx)⟩

theorem conj_mem {τ e α} (hα : Acts μ τ e α) (hβ : Acts ν e E β) {p} (hp : p ∈ pushes 0 (r + 1)) :
    β⁻¹ * p * β ∈ pushes 0 (r + 1) := by
  obtain ⟨γ, _, h⟩ := H.mem_pushes_iff.1 hp
  have := (hβ.inv.mul h).mul hβ
  rw [show e⁻¹ * γ.toRingEquiv * e = (hα.semilinear.restrict γ).toRingEquiv from
    RingEquiv.ext fun x => e.symm_apply_eq.2 (hα.semilinear.apply_restrict γ x).symm] at this
  exact H.mem_pushes this

theorem exists_step {τ e α} (hα : Acts μ τ e α) (hS : ∀ i, τ (S i) ∈ Set.range S) :
    (∀ i, e (withGeneric Ω S i) ∈ Set.range (withGeneric Ω S)) ∧ ∃ E β, Acts ν e E β ∧ IsStep α β := by
  have hC (x) : e (constants k Ω x) = constants k Ω (τ x) := by simpa [constants] using hα.semilinear (C x)
  have hX : e (withGeneric Ω S (.last r)) = withGeneric Ω S (.last r) := by
    simpa [withGeneric] using hα.semilinear X
  have hS' : ∀ i, e (withGeneric Ω S i) ∈ Set.range (withGeneric Ω S) := Fin.lastCases ⟨_, hX.symm⟩ fun i =>
    have ⟨n, hn⟩ := hS i
    ⟨n.castSucc, by simp [withGeneric, hC, hn]⟩
  obtain ⟨E, hE, hJ⟩ := exists_semilinear_extension hα.semilinear H.semilinear hC
  obtain ⟨β, hβ, permutes, -, fixed⟩ := H.fibre.exists_acts hE hS'
  refine ⟨hS', E, β, hβ, H.fill_apply hα hβ hJ, permutes, fixed (.last r) hX, fun p => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [mul_assoc] using H.conj_mem hα hβ h
  · simpa using H.conj_mem hα.inv hβ.inv h

end Compatible
end Family

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
