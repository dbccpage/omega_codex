import Gln.AnabelianGeometry.TeichmullerForms.Prym.TorusMaps
import Gln.AnabelianGeometry.TeichmullerForms.Prym.AbelMaps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.TorusMaps
open Rigidity RiemannSurface Matrix Topology Filter AbcNumberFields.Torelli ComplexConjugate Complex
open Siegel (upperHalfSpace)
open scoped InnerProductSpace Real

theorem eventually_eq_of_discrete {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] (L : AddSubgroup E)
    [DiscreteTopology L] {g : X → E} {a : X} (hg : ContinuousAt g a) (h : ∀ᶠ x in 𝓝 a, g x ∈ L) :
    g =ᶠ[𝓝 a] fun _ => g a := by
  obtain ⟨U, hU, hU'⟩ := (mem_nhds_subtype _ _ _).1
    ((isOpen_discrete {(⟨g a, h.self_of_nhds⟩ : L)}).mem_nhds rfl)
  filter_upwards [h, hg hU] with x hx hx'
  exact congrArg Subtype.val (@hU' ⟨g x, hx⟩ hx')

variable {ι : Type} [Fintype ι] {τ : Matrix ι ι ℂ} {m : ℕ} {s : (ι → ℂ) → ℂ}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {L : AddSubgroup W}
  {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] {x : F} {u u' : ι → F}

theorem eventually_eval_near (v : Place ℂ F) : ∀ᶠ z in 𝓝 0, (near v z).eval (uniformizer v) = z := by
  have : (chartAt ℂ v).target ∈ 𝓝 ((surface F).pt v) := chart_target_mem_nhds ℂ v
  rw [pt_eq_zero] at this
  filter_upwards [this] with z hz
  rw [← chartAt_apply]
  exact (chartAt ℂ v).right_inv hz

theorem isAbelMap_iff {φ : Place ℂ F → ι → ℂ} : IsAbelMap x u τ φ ↔
    ∀ v, ∃ l, IsLift (fun w => (φ w : Torus τ)) v l ∧ deriv l 0 = fun i => form x (u i) v := by
  refine forall_congr' fun v => exists_congr fun l => ?_
  have : (∀ᶠ w in 𝓝 v, φ w - l (w.eval (uniformizer v)) ∈ (periodVector τ).range) ↔
      ∀ᶠ z in 𝓝 0, (l z : Torus τ) = (φ (near v z) : Torus τ) := by
    rw [← map_near, eventually_map]
    refine eventually_congr ((eventually_eval_near v).mono fun z hz => ?_)
    rw [hz, eq_comm, QuotientAddGroup.eq_iff_sub_mem]
  rw [this]
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

theorem isAbelMap_comap {φ : Place ℂ F → ι → ℂ} (h : IsAbelMap x u τ φ)
    (hu : ∀ i, u i ∈ sections (canonicalDivisor ℂ x)) (γ : F →ₐ[ℂ] F) :
    IsAbelMap (γ x) (fun i => γ (u i)) τ fun v => φ (v.comap γ) := by
  refine isAbelMap_iff.2 fun w => ?_
  obtain ⟨l, hl, hd, he⟩ := h (w.comap γ)
  let t : ℂ → ℂ := chartAt ℂ (w.comap γ) ∘ Place.comap γ ∘ near w
  have ht : AnalyticAt ℂ t 0 := by
    have := analyticAt_comap γ ((surface F).param_loc w) (z := (surface F).pt w) (mem_chart_target ℂ w)
    rwa [Surf.loc_pt, pt_eq_zero] at this
  have t₀ : t 0 = 0 := by
    simp only [t, Function.comp_apply, near_zero]
    exact pt_eq_zero _
  refine ⟨l ∘ t, ⟨hl.comp_of_eq ht t₀, ?_⟩, funext fun i => ?_⟩
  · filter_upwards [(((continuous_comap γ).tendsto w).comp (tendsto_near w)).eventually he] with z hz
    rw [← chartAt_apply] at hz
    exact (QuotientAddGroup.eq_iff_sub_mem.2 hz).symm
  · rw [deriv.scomp_of_eq 0 hl.differentiableAt ht.differentiableAt t₀.symm, t₀, hd, ← back_form γ (hu i)]
    simp only [Surf.back, Surf.pull, Surf.jac, Function.comp_apply, Surf.loc_pt]
    rw [pt_eq_zero, zpow_zero, mul_one, zpow_one]
    exact mul_comm _ _

theorem form_sum {α : Type} (S : Finset α) {a : α → F} (h : ∀ j, a j ∈ sections (canonicalDivisor ℂ x)) :
    form x (∑ j ∈ S, a j) = ∑ j ∈ S, form x (a j) := by
  have : form x (∑ j ∈ S, (⟨a j, h j⟩ : sections (canonicalDivisor ℂ x))).1 = ∑ j ∈ S, form x (a j) :=
    map_sum (formMap x) _ S
  simpa using this

theorem isAbelMap_sum {α : Type} (S : Finset α) {u : α → ι → F} {φ : α → Place ℂ F → ι → ℂ}
    (h : ∀ j, IsAbelMap x (u j) τ (φ j)) (hu : ∀ j i, u j i ∈ sections (canonicalDivisor ℂ x)) :
    IsAbelMap x (fun i => ∑ j ∈ S, u j i) τ fun v => ∑ j ∈ S, φ j v := by
  intro v
  choose l hl hd he using fun j => h j v
  refine ⟨fun z => ∑ j ∈ S, l j z, S.analyticAt_fun_sum fun j _ => hl j, funext fun i => ?_, ?_⟩
  · rw [deriv_fun_sum fun j _ => (hl j).differentiableAt, form_sum S (hu · i)]
    simp [hd]
  · filter_upwards [S.eventually_all.2 fun j _ => he j] with w hw
    rw [← Finset.sum_sub_distrib]
    exact sum_mem hw

variable [DecidableEq ι]

theorem eq_zero_iff_const (hτ : τ ∈ upperHalfSpace ι) (hx : Transcendental ℂ x) {φ : Place ℂ F → ι → ℂ}
    (h : IsAbelMap x u τ φ) : (∀ i, u i = 0) ↔ ∀ v w, (φ v : Torus τ) = φ w := by
  have h₀ : form x 0 = 0 := (formMap x).map_zero
  refine ⟨fun H v w => ?_, fun H i => form_injective hx (funext fun v => ?_)⟩
  · have : IsAbelMap x u τ fun _ => 0 := fun v =>
      ⟨fun _ => 0, analyticAt_const, by ext; simp [H, h₀], .of_forall fun _ => by rw [sub_self]; exact zero_mem _⟩
    exact QuotientAddGroup.eq_iff_sub_mem.2 (by simpa only [sub_zero] using h.sub_mem this hτ w v)
  · obtain ⟨l, hl, hd⟩ := isAbelMap_iff.1 h v
    have := discreteTopology_range_periodVector hτ
    have := (eventually_eq_of_discrete (periodVector τ).range (g := fun z => l z - φ v)
      (hl.1.continuousAt.sub continuousAt_const)
      (hl.2.mono fun z hz => QuotientAddGroup.eq_iff_sub_mem.1 (hz.trans (H _ _)))).deriv_eq
    rw [deriv_sub_const, deriv_const, hd] at this
    simpa [h₀] using congrFun this i

theorem sum_eq_zero_iff (hτ : τ ∈ upperHalfSpace ι) (hx : Transcendental ℂ x) {φ : Place ℂ F → ι → ℂ}
    (h : IsAbelMap x u τ φ) (hu : ∀ i, u i ∈ sections (canonicalDivisor ℂ x)) {α : Type} (S : Finset α)
    (γ : α → F ≃ₐ[ℂ] F) (hγ : ∀ j, γ j x = x) : (∀ i, ∑ j ∈ S, γ j (u i) = 0) ↔ ∀ v w : Place ℂ F,
      ∑ j ∈ S, (φ (v.comap (γ j).toAlgHom) : Torus τ) = ∑ j ∈ S, (φ (w.comap (γ j).toAlgHom) : Torus τ) := by
  simp only [← QuotientAddGroup.mk_sum]
  refine eq_zero_iff_const hτ hx (isAbelMap_sum S (u := fun j i => γ j (u i)) (fun j => ?_) fun j i => ?_)
  · simpa [hγ] using isAbelMap_comap h hu (γ j).toAlgHom
  · simpa [hγ] using (IsSemilinear.mem_sections (σ := .refl ℂ) (ε := (γ j).toRingEquiv) (γ j).commutes x _).2 (hu i)

variable {φ : Place ℂ F → Torus τ} {l : Place ℂ F → ℂ → ι → ℂ}

def toCurve (hl : ∀ v, IsLift φ v (l v)) (e : (ι → ℂ) ≃ₗ[ℂ] W) (hL : ∀ z, e z ∈ L ↔ z ∈ (periodVector τ).range) :
    (surface F).Map L where
  lf v z := e (l v z)
  an v := by
    rw [pt_eq_zero]
    exact (e.toContinuousLinearEquiv.analyticAt _).comp (hl v).1
  glue v := by
    simp only [pt_eq_zero]
    filter_upwards [(hl v).2] with z hz
    rw [← map_sub, hL, ← QuotientAddGroup.eq_iff_sub_mem, hz, (hl _).apply_zero, near]

omit [DecidableEq ι] in
theorem derivative_toCurve (hl : ∀ v, IsLift φ v (l v)) (e : (ι → ℂ) ≃ₗ[ℂ] W)
    (hL : ∀ z, e z ∈ L ↔ z ∈ (periodVector τ).range) (v : Place ℂ F) :
    (toCurve hl e hL).curve.vel v = e (deriv (l v) 0) := by
  change deriv _ ((surface F).pt v) = _
  rw [pt_eq_zero]
  exact (e.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 (hl v).1.differentiableAt.hasDerivAt).deriv

theorem exists_differentials (hτ : τ ∈ upperHalfSpace ι) (hx : Transcendental ℂ x) (hl : ∀ v, IsLift φ v (l v)) :
    ∃ u : ι → F, (∀ i, u i ∈ sections (canonicalDivisor ℂ x)) ∧ ∀ v, deriv (l v) 0 = fun i => form x (u i) v := by
  obtain ⟨e, L, hP, -, hL⟩ := exists_principal hτ
  have := hP.1
  choose u hu hu' using fun i : ι => exists_form_eq hx <| (toCurve hl e hL).curve.form_hol <|
    (InnerProductSpace.toDual ℂ _).symm (LinearMap.toContinuousLinearMap (LinearMap.proj i ∘ₗ e.symm.toLinearMap))
  refine ⟨u, hu, fun v => funext fun i => ?_⟩
  rw [hu', Curve.form, derivative_toCurve, InnerProductSpace.toDual_symm_apply]
  simp

theorem exists_level [FiniteDimensional ℂ W] (hτ : τ ∈ upperHalfSpace ι) (hs : IsThetaFunction τ m s) (h₀ : s ≠ 0)
    (e : (ι → ℂ) ≃ₗ[ℂ] W) (he : ∀ z w, ⟪e z, e w⟫_ℂ = riemannForm τ z w)
    (hL : ∀ z, e z ∈ L ↔ z ∈ (periodVector τ).range) : ∃ (s' : W → ℂ) (q : (ι → ℂ) → ℂ), Level L m s' ∧
      Differentiable ℂ q ∧ ∀ z, hol m s' (e z) = exp (q z) * s z := by
  let q (z : ι → ℂ) : ℂ := π * m / 2 * (z ⬝ᵥ (imPart τ)⁻¹ *ᵥ z)
  let s' (w : W) : ℂ := exp (q (e.symm w) - π * m / 2 * ⟪w, w⟫_ℂ) * s (e.symm w)
  have hq : Differentiable ℂ q := by simp only [q, mulVec, dotProduct]; fun_prop
  have hh : hol m s' = (fun z => exp (q z) * s z) ∘ e.symm := funext fun w => by
    simp only [hol, s', ← mul_assoc, ← exp_add, Function.comp_apply]
    rw [show ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) by simp]
    congr 2
    ring
  refine ⟨s', q, ⟨?_, ?_, fun H => h₀ (funext fun z => by simpa [s'] using congrFun H (e z))⟩, hq, by simp [hh]⟩
  swap
  · change Differentiable ℂ (hol m s')
    rw [hh]
    exact (hq.cexp.mul hs.differentiable).comp e.symm.toContinuousLinearEquiv.differentiable
  suffices ∀ a ∈ L, ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ w, s' (w + a) = χ * exp (π * I * m * sy a w) * s' w by
    choose! χ hχ using this
    exact ⟨χ, hχ⟩
  refine e.surjective.forall.2 fun a ha => ?_
  obtain ⟨y, rfl⟩ := (hL a).1 ha
  refine ⟨exp ((-π * m * ∑ i, (y (.inr i) : ℝ) * y (.inl i) : ℝ) * I), norm_exp_ofReal_mul_I _,
    e.surjective.forall.2 fun z => ?_⟩
  have hY : (imPart τ)ᵀ = imPart τ := (hτ.1.map _).eq
  have hU : IsUnit (imPart τ).det := (isUnit_iff_isUnit_det _).1 (hτ.2.isUnit.map ofRealHom.mapMatrix)
  have symm (z w : ι → ℂ) : z ⬝ᵥ (imPart τ)⁻¹ *ᵥ w = w ⬝ᵥ (imPart τ)⁻¹ *ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hY, dotProduct_comm]
  have k₀ : star (periodVector τ y) = periodVector τ y + (2 * I) • imPart τ *ᵥ fun i => (y (.inr i) : ℂ) := by
    refine funext fun i => Complex.ext ?_ ?_ <;> simp [periodVector, mulVec, dotProduct, imPart]
    ring
  have k₁ (w : ι → ℂ) : star (periodVector τ y) ⬝ᵥ (imPart τ)⁻¹ *ᵥ w =
      periodVector τ y ⬝ᵥ (imPart τ)⁻¹ *ᵥ w + 2 * I * ((fun i => (y (.inr i) : ℂ)) ⬝ᵥ w) := by
    rw [k₀, add_dotProduct, smul_dotProduct, symm (_ *ᵥ _), mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec,
      dotProduct_comm w, smul_eq_mul]
  have k₂ : (fun i => (y (.inr i) : ℂ)) ⬝ᵥ periodVector τ y = ∑ i, (y (.inr i) : ℂ) * y (.inl i) -
      (fun i => (y (.inr i) : ℂ)) ⬝ᵥ τ *ᵥ fun i => (y (.inr i) : ℂ) := dotProduct_sub _ _ _
  have k₃ := sub_conj ⟪e (periodVector τ y), e z⟫_ℂ
  rw [inner_conj_symm] at k₃
  simp only [s', ← map_add, e.symm_apply_apply, hs.automorphy, Siegel.e, ← mul_assoc, ← exp_add, sy]
  congr 2
  simp only [q, he, riemannForm, star_add, add_dotProduct, mulVec_add, dotProduct_add] at k₃ ⊢
  push_cast at k₃ ⊢
  linear_combination (π * m / 2 : ℂ) *
    (k₃ + symm z (periodVector τ y) - 2 * k₁ z - k₁ (periodVector τ y) - 2 * I * k₂)

open Classical in
theorem gram_iff_zeroSum (hτ : τ ∈ upperHalfSpace ι) (hl : ∀ v, IsLift φ v (l v))
    (hu : ∀ v, deriv (l v) 0 = fun i => form x (u i) v) (hm : 0 < m) (hs : IsThetaFunction τ m s) (h₀ : s ≠ 0)
    (c : ℕ) :
    (∀ i j, (surface F).int (fun v => form x (u i) v * conj (form x (u j) v)) = c * ((τ i j).im : ℂ)) ↔
      ∃ κ : Torus τ, ∀ (a : ι → ℂ) (Z : Multiset (Place ℂ F)),
        (∀ v, analyticOrderAt (fun t => s (l v t - a)) 0 = Z.count v) →
          (Z.map φ).sum + κ = m • c • (a : Torus τ) := by
  obtain ⟨e, L, hP, he, hL⟩ := exists_principal hτ
  have := hP.1
  obtain ⟨s', q, hs', hq, hh⟩ := exists_level hτ hs h₀ e he hL
  let M := toCurve hl e hL
  obtain ⟨α, -, hα, -⟩ := M.curve.exists_class
  obtain ⟨κ, hκ⟩ := e.surjective.exists.1 (Curve.zeroSum _ L _ L M.curve M m s' α hs' fun v w => (hα w v).symm)
  have hx (v) : M.curve.x v = e (l v 0) := congrArg (fun t => e (l v t)) (pt_eq_zero v)
  have zeros (a Z) : M.curve.Zeros m s' (e a) Z ↔ ∀ v, analyticOrderAt (fun t => s (l v t - a)) 0 = Z.count v := by
    refine forall_congr' fun v => Eq.congr_left ?_
    have ha := ((hl v).sub a).1
    have hb : AnalyticAt ℂ (fun t => exp (q (l v t - a))) 0 :=
      ((osgood isOpen_univ hq.differentiableOn _ trivial).comp ha).cexp
    change analyticOrderAt (fun t => hol m s' (e (l v t) - e a)) ((surface F).pt v) = _
    simp only [← map_sub, hh, pt_eq_zero]
    refine (analyticOrderAt_mul hb ((analyticAt_theta hs _).comp ha)).trans ?_
    rw [hb.analyticOrderAt_eq_zero.2 (exp_ne_zero _), zero_add, Function.comp_def]
  have key (a Z) (hZ : M.curve.Zeros m s' (e a) Z) :
      (Z.map φ).sum + (κ : Torus τ) = m • (e.symm (α (e a)) : Torus τ) := by
    have h₁ : (Z.map φ).sum = (e.symm (M.curve.sum Z) : Torus τ) := by
      clear hZ
      induction Z using Multiset.induction with
      | empty => simp [Curve.sum]
      | cons v Z ih => simp [Curve.sum, ih, hx, (hl v).apply_zero]
    rw [h₁, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem, ← hL]
    simpa only [map_sub, map_add, map_nsmul, e.apply_symm_apply] using hκ _ _ hZ
  rw [← gram_eq_iff (m := M) hτ e he fun v => by rw [derivative_toCurve, hu]]
  have scalar : (∀ z w, M.curve.gram z w = c * ⟪z, w⟫_ℂ) ↔ ∀ w, α w = c • w := by
    simp only [hα, ← inner_smul_right, Nat.cast_smul_eq_nsmul]
    exact ⟨fun H w => ext_inner_left ℂ (H · w), fun H z w => by rw [H]⟩
  rw [scalar]
  refine ⟨fun H => ⟨κ, fun a Z hZ => ?_⟩, ?_⟩
  · rw [key a Z ((zeros a Z).2 hZ), H, map_nsmul, e.symm_apply_apply, QuotientAddGroup.mk_nsmul]
  rintro ⟨κ', H⟩ w
  obtain ⟨κ', rfl⟩ := QuotientAddGroup.mk_surjective κ'
  obtain ⟨v⟩ : Nonempty (Place ℂ F) := inferInstance
  obtain ⟨w₀, hw₀⟩ := Function.ne_iff.1 hs'.2.2
  let β : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := m • (α - c • .id ℂ _)
  have hc : Continuous fun w => s' (M.curve.x v - w) := hs'.continuous.comp (by fun_prop)
  have mem : ∀ᶠ w in 𝓝 (M.curve.x v - w₀), β w - e (κ - κ') ∈ L := by
    refine (hc.continuousAt.eventually_ne (y := 0) (by simpa using hw₀)).mono (e.surjective.forall.2 fun a ha => ?_)
    obtain ⟨Z, hZ⟩ := (M.curve.exists_zeros hs' (e a)).2 ⟨v, ha⟩
    rw [show β (e a) = e (m • e.symm (α (e a)) - m • c • a) by
        simp only [map_sub, map_nsmul, e.apply_symm_apply, ← smul_sub]; rfl,
      ← map_sub, hL, ← QuotientAddGroup.eq_iff_sub_mem]
    simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul]
    rw [← key a Z hZ, ← H a Z ((zeros a Z).1 hZ)]
    abel
  have hβ := (eventually_eq_of_discrete L (by fun_prop) mem).fderiv_eq (𝕜 := ℂ)
  rw [fderiv_sub_const, β.fderiv, fderiv_fun_const] at hβ
  have : m • (α w - c • w) = 0 := DFunLike.congr_fun hβ w
  rw [← Nat.cast_smul_eq_nsmul ℂ m] at this
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (mod_cast hm.ne'))

end MainClauses.AnabelianReciprocity.Forms.Prym.TorusMaps
