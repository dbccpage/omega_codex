import Gln.AnabelianGeometry.TeichmullerForms.Prym.Polarisations
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Jacobians

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity RiemannSurface Siegel Matrix ComplexConjugate Topology Polarisations
open AbcNumberFields.Torelli (Surf Principal sy)
open scoped InnerProductSpace

variable {ι ι' : Type} [Fintype ι] {F E : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]
  [Field E] [Algebra ℂ E] [IsFunctionField ℂ E]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {L : AddSubgroup W}
  {c : ℕ} {x x' f f' : F} {u : ι → F} {τ : Matrix ι ι ℂ} {φ φ' : Place ℂ F → ι → ℂ} {m : (surface F).Map L}

namespace AbelMaps

theorem eventually_nhds_iff (v : Place ℂ F) (P : Place ℂ F → ℂ → Prop) :
    (∀ᶠ w in 𝓝 v, P w (w.eval (uniformizer v))) ↔ ∀ᶠ z in 𝓝 ((surface F).pt v), P ((surface F).loc v z) z := by
  rw [← (surface F).map_loc_nhds v, Filter.eventually_map]
  exact Filter.eventually_congr ((eventually_eval_loc v).mono fun z hz => by rw [hz])

theorem curve_form_apply {S : Surf} (m : S.Map L) (w : W) (P : S.C) :
    m.curve.form w P = ⟪w, m.curve.vel P⟫_ℂ := rfl

theorem form_sum_smul (hu : ∀ i, u i ∈ sections (canonicalDivisor ℂ x)) (a : ι → ℂ) (v : Place ℂ F) :
    form x (∑ i, a i • u i) v = ∑ i, a i * form x (u i) v := by
  have := map_sum (formMap x) (fun i => a i • ⟨u i, hu i⟩) .univ
  simp only [map_smul] at this
  simpa [-map_sum] using congrFun this v

theorem mem_sections_iff_holAt (hx : Transcendental ℂ x) :
    f ∈ sections (canonicalDivisor ℂ x) ↔ ∀ v, (surface F).HolAt 1 (form x f) v :=
  ⟨holAt_form, fun h => (exists_form_eq hx h).elim fun _ h => form_injective hx h.2 ▸ h.1⟩

omit [IsFunctionField ℂ F] [IsFunctionField ℂ E] in
theorem transcendental_algEquiv (σ : F ≃ₐ[ℂ] E) (hx : Transcendental ℂ x) : Transcendental ℂ (σ x) :=
  (isAlgebraic_algHom_iff σ.toAlgHom σ.injective).not.2 hx

theorem form_algEquiv (σ : F ≃ₐ[ℂ] E) (hf : f ∈ sections (canonicalDivisor ℂ x)) :
    form (σ x) (σ f) = (surface E).back (surface F) (comapHomeomorph σ) 1 0 (form x f) :=
  (back_form σ.toAlgHom hf).symm

theorem algEquiv_mem_sections (σ : F ≃ₐ[ℂ] E) (hx : Transcendental ℂ x)
    (hf : f ∈ sections (canonicalDivisor ℂ x)) : σ f ∈ sections (canonicalDivisor ℂ (σ x)) := by
  rw [mem_sections_iff_holAt (transcendental_algEquiv σ hx), form_algEquiv σ hf]
  exact fun v => (isIso_comapHomeomorph σ).holAt_iff.2 (holAt_form hf _)

theorem int_form_algEquiv (σ : F ≃ₐ[ℂ] E) (hf : f ∈ sections (canonicalDivisor ℂ x))
    (hf' : f' ∈ sections (canonicalDivisor ℂ x)) :
    (surface E).int (fun v => form (σ x) (σ f) v * conj (form (σ x) (σ f') v)) =
      (surface F).int fun v => form x f v * conj (form x f' v) := by
  rw [← (isIso_comapHomeomorph σ).int_back, form_algEquiv σ hf, form_algEquiv σ hf']
  congr 1 with v
  simp only [Surf.back, Surf.pull, zpow_one, zpow_zero, mul_one, map_mul]
  ring

theorem int_form_sum_smul (hu : ∀ i, u i ∈ sections (canonicalDivisor ℂ x)) {A : Matrix ι ι ℂ}
    (hA : ∀ i j, (surface F).int (fun v => form x (u i) v * conj (form x (u j) v)) = A i j)
    (M : Matrix ι' ι ℂ) (i j : ι') :
    (surface F).int (fun v => form x (∑ k, M i k • u k) v * conj (form x (∑ k, M j k • u k) v)) =
      (M * A * Mᴴ) i j := by
  obtain ⟨L, m, hm⟩ := exists_isJacobian (surface F)
  choose w hw using fun i => hm.exists_form _ (holAt_form (hu i))
  have sum (i) : form x (∑ k, M i k • u k) = m.curve.form (∑ k, conj (M i k) • w k) := by
    ext
    simp [form_sum_smul hu, ← hw, curve_form_apply, mul_comm]
  simp only [← hw] at hA
  simp only [sum]
  refine (hm.minimal _ _).trans ?_
  simp only [inner_sum, inner_smul_right]
  simp only [sum_inner, inner_smul_left, (hm.minimal _ _).symm.trans (hA _ _)]
  simp [mul_apply, mul_comm]

end AbelMaps
open AbelMaps

theorem IsAbelMap.exists_map (h : IsAbelMap x u τ φ) (e : (ι → ℂ) →ₗ[ℂ] W)
    (he : ∀ y, e (periodVector τ y) ∈ L) :
    ∃ m : (surface F).Map L, ∀ v, m.curve.x v = e (φ v) ∧ m.curve.vel v = e fun i => form x (u i) v := by
  choose f analytic deriv near using h
  have (v : Place ℂ F) := (eventually_nhds_iff v fun w z => φ w - f v z ∈ (periodVector τ).range).1 (near v)
  refine ⟨⟨fun v z => e (f v z + (φ v - f v 0)), fun v => ?_, fun v => (this v).mono fun z hz => ?_⟩,
    fun v => ⟨by simp [AbcNumberFields.Torelli.Curve.x], ?_⟩⟩
  · rw [pt_eq_zero]
    exact (e.toContinuousLinearMap.analyticAt _).comp ((analytic v).add analyticAt_const)
  · obtain ⟨y, hy⟩ := sub_mem (this v).self_of_nhds hz
    convert he y using 1
    simp only [hy, pt_eq_zero, loc_zero, map_add, map_sub]
    abel
  · simp only [AbcNumberFields.Torelli.Curve.vel, pt_eq_zero, ← deriv]
    exact (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      ((analytic v).differentiableAt.hasDerivAt.add_const _)).deriv

theorem IsAbelMap.sub_integral_mem (h : IsAbelMap x u τ φ) (hτ : τ ∈ upperHalfSpace ι) {v w : Place ℂ F}
    {I : (Place ℂ F → ℂ) → (Place ℂ F → ℂ) → ℂ} (hI : (surface F).Joins v w I) :
    φ w - φ v - (fun i => I (form x (u i)) 0) ∈ (periodVector τ).range := by
  classical
  obtain ⟨e, L, ⟨_, -⟩, he, hL⟩ := exists_principal hτ
  obtain ⟨m, hm⟩ := h.exists_map e.toLinearMap fun y => (hL _).2 ⟨y, rfl⟩
  obtain ⟨y, hy, mem⟩ := e.surjective.exists.1 (exists_integral_of_joins m hI)
  have (i : ι) : form x (u i) = m.curve.form (e (imPart τ i)) := by
    ext
    simp [curve_form_apply, hm, he, riemannForm_imPart hτ]
  rw [← hL]
  simpa [this, hy, he, riemannForm_imPart hτ, hm] using mem

theorem IsAbelMap.sub_mem (h : IsAbelMap x u τ φ) (h' : IsAbelMap x u τ φ') (hτ : τ ∈ upperHalfSpace ι)
    (v w : Place ℂ F) : φ w - φ v - (φ' w - φ' v) ∈ (periodVector τ).range := by
  obtain ⟨I, hI⟩ := (AbcNumberFields.Torelli.Abel.done.joinLaws (surface F)).1 v w
  simpa using AddSubgroup.sub_mem _ (h.sub_integral_mem hτ hI) (h'.sub_integral_mem hτ hI)

theorem IsAbelMap.sum_principalDivisor_mem (h : IsAbelMap x u τ φ) (hτ : τ ∈ upperHalfSpace ι) {f : F}
    (hf : f ≠ 0) : ((principalDivisor ℂ f).sum fun v n => n • φ v) ∈ (periodVector τ).range := by
  classical
  obtain ⟨e, L, ⟨_, -⟩, -, hL⟩ := exists_principal hτ
  obtain ⟨m, hm⟩ := h.exists_map e.toLinearMap fun y => (hL _).2 ⟨y, rfl⟩
  simpa only [← hL, AbcNumberFields.Torelli.Curve.aj, hm, map_finsuppSum, map_zsmul, LinearEquiv.coe_coe]
    using AbcNumberFields.Torelli.Abel.done.abelSum _ L m.curve _ _ (isDiv_eval hf)

variable [FiniteDimensional ℂ W]

theorem isAbelMap_comp (m : (surface F).Map L) (β : W →ₗ[ℂ] ι → ℂ)
    (hβ : ∀ l ∈ L, β l ∈ (periodVector τ).range) (hu : ∀ v i, β (m.curve.vel v) i = form x (u i) v) :
    IsAbelMap x u τ fun v => β (m.curve.x v) := fun v => by
  rw [← pt_eq_zero v]
  refine ⟨β ∘ m.lf v, (β.toContinuousLinearMap.analyticAt _).comp (m.an v),
    (β.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (m.an v).differentiableAt.hasDerivAt).deriv.trans
      (funext (hu v)),
    (eventually_nhds_iff v fun w z => β (m.curve.x w) - β (m.lf v z) ∈ (periodVector τ).range).2 ?_⟩
  exact (m.glue v).mono fun z hz => map_sub β _ _ ▸ hβ _ (sub_mem_comm_iff.1 hz)

def periodGroup (x : F) (u : ι → F) : AddSubgroup (ι → ℂ) :=
  .closure {z | ∃ v I, (surface F).Joins v v I ∧ z = fun i => I (form x (u i)) 0}

omit [Fintype ι] in
theorem IsJacobian.periodGroup_eq (hm : IsJacobian m) (β : W →ₗ[ℂ] ι → ℂ)
    (hu : ∀ v i, β (m.curve.vel v) i = form x (u i) v) : periodGroup x u = L.map β.toAddMonoidHom := by
  have := hm.principal.1
  obtain ⟨w, hw⟩ : ∃ w : ι → W, ∀ i y, ⟪w i, y⟫_ℂ = β y i :=
    ⟨fun i => (InnerProductSpace.toDual ℂ W).symm (LinearMap.proj i ∘ₗ β).toContinuousLinearMap, by simp⟩
  have form (i) : form x (u i) = m.curve.form (w i) := funext fun v => ((hw i _).trans (hu v i)).symm
  rw [← hm.closure_eq, AddMonoidHom.map_closure, periodGroup]
  refine congrArg AddSubgroup.closure (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨v, I, hI, rfl⟩
    obtain ⟨y, hy, -⟩ := exists_integral_of_joins m hI
    exact ⟨y, ⟨v, I, hI, hy⟩, by simp [form, hy, hw]⟩
  · rintro _ ⟨y, ⟨v, I, hI, hy⟩, rfl⟩
    exact ⟨v, I, hI, by simp [form, hy, hw]⟩

omit [Fintype ι] [FiniteDimensional ℂ W] in
theorem IsJacobian.exists_linearMap (hm : IsJacobian m) (hu : ∀ i, u i ∈ sections (canonicalDivisor ℂ x)) :
    ∃ β : W →ₗ[ℂ] ι → ℂ, ∀ v i, β (m.curve.vel v) i = form x (u i) v := by
  choose w hw using fun i => hm.exists_form _ (holAt_form (hu i))
  exact ⟨.pi fun i => innerₛₗ ℂ (w i), fun v i => congrFun (hw i) v⟩

theorem exists_isAbelMap_iff (hτ : τ ∈ upperHalfSpace ι) (hu : ∀ i, u i ∈ sections (canonicalDivisor ℂ x)) :
    (∃ φ, IsAbelMap x u τ φ) ↔ periodGroup x u ≤ (periodVector τ).range := by
  refine ⟨fun ⟨φ, h⟩ => (AddSubgroup.closure_le _).2 ?_, fun h => ?_⟩
  · rintro _ ⟨v, I, hI, rfl⟩
    simpa only [sub_self, zero_sub, neg_mem_iff, SetLike.mem_coe] using h.sub_integral_mem hτ hI
  obtain ⟨L, m, hm⟩ := exists_isJacobian (surface F)
  obtain ⟨β, hβ⟩ := hm.exists_linearMap hu
  rw [hm.periodGroup_eq β hβ] at h
  exact ⟨_, isAbelMap_comp m β (fun l hl => h ⟨l, hl, rfl⟩) hβ⟩

theorem IsNormalised.periodGroup_le (h : IsNormalised c x u τ) : periodGroup x u ≤ (periodVector τ).range :=
  (exists_isAbelMap_iff h.mem h.holomorphic).1 h.exists_abelMap

theorem periodGroup_sum_smul (hu : ∀ i, u i ∈ sections (canonicalDivisor ℂ x)) (M : Matrix ι' ι ℂ) :
    periodGroup x (fun i => ∑ j, M i j • u j) = (periodGroup x u).map M.mulVecLin.toAddMonoidHom := by
  obtain ⟨L, m, hm⟩ := exists_isJacobian (surface F)
  obtain ⟨β, hβ⟩ := hm.exists_linearMap hu
  rw [hm.periodGroup_eq β hβ, AddSubgroup.map_map]
  exact hm.periodGroup_eq (M.mulVecLin ∘ₗ β) (by simp [form_sum_smul hu, mulVec, dotProduct, hβ])

omit [Fintype ι] in
theorem AbelMaps.periodGroup_algEquiv_le (σ : F ≃ₐ[ℂ] E) (hu : ∀ i, u i ∈ sections (canonicalDivisor ℂ x)) :
    periodGroup (σ x) (fun i => σ (u i)) ≤ periodGroup x u := AddSubgroup.closure_mono <| by
  rintro _ ⟨v, I, hI, rfl⟩
  obtain ⟨J, hJ, h⟩ := exists_joins_of_isIso (isIso_comapHomeomorph σ) hI
  exact ⟨_, J, hJ, by simp only [form_algEquiv σ (hu _), h]⟩

omit [Fintype ι] in
theorem periodGroup_algEquiv (σ : F ≃ₐ[ℂ] E) (hx : Transcendental ℂ x)
    (hu : ∀ i, u i ∈ sections (canonicalDivisor ℂ x)) :
    periodGroup (σ x) (fun i => σ (u i)) = periodGroup x u :=
  (periodGroup_algEquiv_le σ hu).antisymm
    (by simpa using periodGroup_algEquiv_le σ.symm fun i => algEquiv_mem_sections σ hx (hu i))

theorem IsJacobian.isNormalised_iff [DecidableEq ι] (hm : IsJacobian m) (hx : Transcendental ℂ x)
    (hu : ∀ i, u i ∈ sections (canonicalDivisor ℂ x)) :
    IsNormalised c x u τ ↔ ∃ e : (ι → ℂ) →ₗ[ℂ] W, IsPolarised c τ e ∧ (∀ y, e (periodVector τ y) ∈ L) ∧
      ∀ i, m.curve.form (e (imPart τ i)) = form x (u i) := by
  have key (hτ : τ ∈ upperHalfSpace ι) {e : (ι → ℂ) →ₗ[ℂ] W}
      (he : ∀ i, m.curve.form (e (imPart τ i)) = form x (u i)) :
      IsNormalised c x u τ ↔ IsPolarised c τ e ∧ ∀ y, e (periodVector τ y) ∈ L := by
    have abel := exists_isAbelMap_iff hτ hu
    rw [hm.periodGroup_eq (polarAdjoint τ e) fun v i => congrFun (he i) v,
      AddSubgroup.map_le_iff_le_comap] at abel
    simp only [isPolarised_iff_gram hτ, ← forall_polarAdjoint_mem_iff hτ hm.principal, ← hm.minimal _ _,
      AbcNumberFields.Torelli.Curve.gram, he]
    exact ⟨fun h => ⟨h.gram, abel.1 h.exists_abelMap⟩, fun h => ⟨hτ, hx, hu, abel.2 h.2, h.1⟩⟩
  refine ⟨fun h => ?_, fun ⟨e, he, mem, form⟩ => (key he.mem form).2 ⟨he, mem⟩⟩
  choose w hw using fun i => hm.exists_form _ (holAt_form (hu i))
  let e := Fintype.linearCombination ℂ w ∘ₗ (imPart τ)⁻¹.vecMulLinear
  have form (i) : m.curve.form (e (imPart τ i)) = form x (u i) := by
    change m.curve.form (∑ j, (imPart τ * (imPart τ)⁻¹) i j • w j) = _
    simp [mul_nonsing_inv _ (isUnit_det_imPart h.mem), one_apply, hw]
  exact ⟨e, and_assoc.1 ⟨(key h.mem form).1 h, form⟩⟩

theorem IsNormalised.smul_mem_periodGroup (h : IsNormalised c x u τ) (y : ι ⊕ ι → ℤ) :
    (c : ℂ) • periodVector τ y ∈ periodGroup x u := by
  classical
  obtain ⟨L, m, hm⟩ := exists_isJacobian (surface F)
  obtain ⟨e, he, mem, form⟩ := (hm.isNormalised_iff h.transcendental h.holomorphic).1 h
  rw [hm.periodGroup_eq (polarAdjoint τ e) fun v i => congrFun (form i) v]
  exact ⟨_, mem y, he.polarAdjoint_apply _⟩

theorem IsNormalised.linearIndependent (h : IsNormalised c x u τ) (hc : 0 < c) : LinearIndependent ℂ u := by
  classical
  obtain ⟨L, m, hm⟩ := exists_isJacobian (surface F)
  obtain ⟨e, he, -, hu⟩ := (hm.isNormalised_iff h.transcendental h.holomorphic).1 h
  refine Fintype.linearIndependent_iffₛ.2 fun a b hab i => ?_
  have sum (a : ι → ℂ) : form x (∑ i, a i • u i) = m.curve.form (e (∑ i, conj (a i) • imPart τ i)) := by
    ext
    simp [form_sum_smul h.holomorphic, ← hu, curve_form_apply, mul_comm]
  have := he.injective hc (hm.form_injective ((sum a).symm.trans (hab ▸ sum b)))
  simpa [riemannForm_sum_imPart h.mem, Pi.single_apply] using congr(riemannForm τ $this (Pi.single i 1))

theorem gram_eq_iff [DecidableEq ι] [DiscreteTopology L] (hτ : τ ∈ upperHalfSpace ι) (e : (ι → ℂ) ≃ₗ[ℂ] W)
    (he : ∀ z w, ⟪e z, e w⟫_ℂ = riemannForm τ z w) (hm : ∀ v, m.curve.vel v = e fun i => form x (u i) v) :
    (∀ z w, m.curve.gram z w = c * ⟪z, w⟫_ℂ) ↔
      ∀ i j, (surface F).int (fun v => form x (u i) v * conj (form x (u j) v)) = c * ((τ i j).im : ℂ) := by
  have form (i) : form x (u i) = m.curve.form (e (imPart τ i)) := by
    ext
    simp [curve_form_apply, hm, he, riemannForm_imPart hτ]
  have im (i j) : ((τ i j).im : ℂ) = ⟪e (imPart τ i), e (imPart τ j)⟫_ℂ := by
    rw [he, riemannForm_imPart hτ, ← hτ.1.apply]
    rfl
  simp only [form, im]
  refine ⟨fun h _ _ => h _ _, fun h => e.surjective.forall₂.2 fun z w => ?_⟩
  obtain ⟨α, -, hα, -⟩ := m.curve.exists_class
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := exists_sum_imPart hτ z, exists_sum_imPart hτ w
  simp only [hα, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    (hα _ _).symm.trans (h _ _), Finset.mul_sum, mul_left_comm (c : ℂ)]

theorem IsNormalised.algEquiv (h : IsNormalised c x u τ) (σ : F ≃ₐ[ℂ] E) :
    IsNormalised c (σ x) (fun i => σ (u i)) τ :=
  have hu (i) := algEquiv_mem_sections σ h.transcendental (h.holomorphic i)
  ⟨h.mem, transcendental_algEquiv σ h.transcendental, hu,
    (exists_isAbelMap_iff h.mem hu).2 ((periodGroup_algEquiv_le σ h.holomorphic).trans h.periodGroup_le),
    fun i j => (int_form_algEquiv σ (h.holomorphic i) (h.holomorphic j)).trans (h.gram i j)⟩

variable {G : Type} [Group G] {Λ : Subgroup G} [MulSemiringAction G F] [SMulCommClass G ℂ F]

theorem IsPrymBasis.mul_derivative (h : IsPrymBasis Λ c x u τ) (hx' : Transcendental ℂ x')
    (hG : ∀ γ : G, γ • x' = x') : IsPrymBasis Λ c x' (fun i => u i * derivative ℂ x' x) τ := by
  have ne := (derivative_ne_zero_iff hx').2 h.transcendental
  have hol (f : F) :
      f * derivative ℂ x' x ∈ sections (canonicalDivisor ℂ x') ↔ f ∈ sections (canonicalDivisor ℂ x) := by
    rw [mem_sections_iff_holAt hx', mem_sections_iff_holAt h.transcendental, form_mul_derivative hx']
  have fixed (γ : G) : γ • derivative ℂ x' x = derivative ℂ x' x := by
    simpa [hG, h.invariant] using map_derivative (MulSemiringAction.toAlgHom ℂ F γ) x' x
  refine ⟨⟨h.mem, hx', fun i => (hol _).2 (h.holomorphic i), ?_, ?_⟩, hG, ?_⟩
  · simpa only [IsAbelMap, form_mul_derivative hx'] using h.exists_abelMap
  · simpa only [form_mul_derivative hx'] using h.gram
  refine Submodule.ext ((mul_right_surjective₀ ne).forall.2 fun f => ?_)
  simpa only [Submodule.mem_inf, hol, mem_prymPart, smul_mul', fixed, Submodule.mem_span_range_iff_exists_fun,
    ← smul_mul_assoc, ← Finset.sum_mul, mul_left_inj' ne, mul_eq_zero_iff_right ne]
    using SetLike.ext_iff.1 h.span_eq f

end MainClauses.AnabelianReciprocity.Forms.Prym
