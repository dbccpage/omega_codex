import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.SmoothPoints
open Filter Topology Asymptotics MvPolynomial
open scoped ContDiff

section analysis
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {x : E}

theorem analyticAt_of_implicit [CompleteSpace E] [FiniteDimensional ℂ V] {w : E → V} (hw : ContinuousAt w x)
    (h : ∀ v : V, (∀ Ψ : E × V → ℂ, AnalyticAt ℂ Ψ (x, w x) → (∀ᶠ y in 𝓝 x, Ψ (y, w y) = 0) →
      HasDerivAt (fun t : ℂ => Ψ (x, w x + t • v)) 0 0) → v = 0) : AnalyticAt ℂ w x := by
  have := FiniteDimensional.complete ℂ V
  let S : Submodule ℂ (Module.Dual ℂ V) :=
    { carrier := {ℓ | ∃ Ψ : E × V → ℂ, AnalyticAt ℂ Ψ (x, w x) ∧ (∀ᶠ y in 𝓝 x, Ψ (y, w y) = 0) ∧
        HasFDerivAt (fun v => Ψ (x, v)) ℓ.toContinuousLinearMap (w x)}
      zero_mem' := ⟨0, analyticAt_const, by simp, hasFDerivAt_const (0 : ℂ) _⟩
      add_mem' := fun ⟨Ψ, a, b, c⟩ ⟨Ψ', a', b', c'⟩ =>
        ⟨Ψ + Ψ', a.add a', (b.and b').mono fun y h => by simp [h.1, h.2], c.add c'⟩
      smul_mem' := fun t _ ⟨Ψ, a, b, c⟩ =>
        ⟨t • Ψ, a.const_smul, b.mono fun y h => by simp [h], c.const_smul t⟩ }
  have hS : S.dualCoannihilator = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => h v fun Ψ a b => by
    have c := a.curry_right.differentiableAt.hasFDerivAt
    exact HasDerivAt.congr_deriv (c.hasLineDerivAt v)
      ((Submodule.mem_dualCoannihilator v).1 hv (ContinuousLinearMap.toLinearMap _) ⟨Ψ, a, b, c⟩)
  let b := Module.finBasis ℂ V
  have hb (j) : b.coord j ∈ S := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S), hS]
    simp
  choose Ψ h₁ h₂ h₃ using hb
  let Φ (q : E × V) := ∑ j, Ψ j q • b j
  have hΦ : AnalyticAt ℂ Φ (x, w x) := Finset.analyticAt_fun_sum _ fun j _ => (h₁ j).smul analyticAt_const
  have h₀ : ∀ᶠ y in 𝓝 x, Φ (y, w y) = 0 := (eventually_all.2 h₂).mono fun y h => by simp [Φ, h]
  have hi : (fderiv ℂ Φ (x, w x) ∘L .inr ℂ _ _).IsInvertible := by
    rw [(hΦ.differentiableAt.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)).unique
      (HasFDerivAt.fun_sum fun j _ => (h₃ j).smul_const (b j))]
    exact ⟨.refl _ _, by ext; simp⟩
  have hc : ContDiffAt ℂ ω Φ (x, w x) := hΦ.contDiffAt
  refine (hc.contDiffAt_implicitFunction (by simp) hi).analyticAt.congr ?_
  filter_upwards [h₀, (continuousAt_id.prodMk hw).eventually
    (hc.eventually_apply_eq_iff_implicitFunction (by simp) hi)] with y e h
  exact h.1 (e.trans h₀.self_of_nhds.symm)

theorem exists_localInverse [FiniteDimensional ℂ E] {G : E → E} {D : E →L[ℂ] E} (hG : AnalyticAt ℂ G x)
    (hD : HasFDerivAt G D x) (h : Function.Injective D) :
    ∃ Ψ, AnalyticAt ℂ Ψ (G x) ∧ (∀ᶠ v in 𝓝 x, Ψ (G v) = v) ∧ ∀ᶠ v in 𝓝 (G x), G (Ψ v) = v := by
  have := FiniteDimensional.complete ℂ E
  let e := (LinearEquiv.ofInjectiveEndo D.toLinearMap h).toContinuousLinearEquiv
  have he : HasFDerivAt G e.toContinuousLinearMap x := hD
  have hc : ContDiffAt ℂ ω G x := hG.contDiffAt
  have hs := hc.hasStrictFDerivAt' he (by simp)
  exact ⟨_, (hc.to_localInverse he (by simp)).analyticAt, hs.eventually_left_inverse,
    hs.eventually_right_inverse⟩

theorem eventually_eq_zero {F : E → V} {D : E →L[ℂ] V} {r : E → E} (hF : HasStrictFDerivAt F D x)
    (hx : F x = 0) (h₁ : (fun v => v - r v) =O[𝓝 x] F) (h₂ : (fun v => F (r v)) =o[𝓝 x] F)
    (π : V →L[ℂ] V) (hπ : ∀ v, π (D v) = D v) : ∀ᶠ v in 𝓝 x, π (F v) = 0 → F v = 0 := by
  have hr : Tendsto r (𝓝 x) (𝓝 x) := by
    simpa using tendsto_id.sub (h₁.trans_tendsto (hx ▸ hF.continuousAt.tendsto))
  have h := ((hF.isLittleO.comp_tendsto (tendsto_id.prodMk_nhds hr)).trans_isBigO h₁).add h₂
  have : (fun v => F v - π (F v)) =o[𝓝 x] F := (h.sub ((π.isBigO_comp _ _).trans_isLittleO h)).congr_left
    fun v => by simp only [Function.comp_apply, id, map_add, map_sub, hπ]; abel
  filter_upwards [this.def one_half_pos] with v hv e
  rw [e, sub_zero] at hv
  exact norm_le_zero_iff.1 (by linarith)

theorem exists_parametrisation [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {F : E → V} {U : E → W} {r : E → E} (hF : AnalyticAt ℂ F x) (hU : AnalyticAt ℂ U x) (hx : F x = 0)
    (h₁ : (fun v => v - r v) =O[𝓝 x] F) (h₂ : (fun v => F (r v)) =o[𝓝 x] F)
    (h : ∀ v, fderiv ℂ F x v = 0 → fderiv ℂ U x v = 0 → v = 0) :
    ∃ Φ, AnalyticAt ℂ Φ (U x) ∧ (∀ᶠ v in 𝓝 x, F v = 0 → Φ (U v) = v) ∧ ∀ᶠ z in 𝓝 (U x),
      F (Φ z) = 0 ∧ ((∀ w, ∃ v, fderiv ℂ F x v = 0 ∧ fderiv ℂ U x v = w) → U (Φ z) = z) := by
  set D := fderiv ℂ F x
  set D' := fderiv ℂ U x
  obtain ⟨S, hS⟩ : ∃ S : V →L[ℂ] E, ∀ v, D (S (D v)) = D v := by
    obtain ⟨a, ha⟩ := D.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective (by simp)
    obtain ⟨S, rfl⟩ := a.exists_extend
    exact ⟨S.toContinuousLinearMap, fun v => congr(($ha ⟨D v, v, rfl⟩).1)⟩
  obtain ⟨L, hL, hL'⟩ : ∃ L : W →L[ℂ] E, (∀ w, D (L w) = 0) ∧ ∀ v, D v = 0 → L (D' v) = v := by
    obtain ⟨a, ha⟩ := (D'.toLinearMap ∘ₗ D.ker.subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (h v v.2 hv))
    exact ⟨(D.ker.subtype ∘ₗ a).toContinuousLinearMap, fun w => (a w).2, fun v hv => congr(($ha ⟨v, hv⟩).1)⟩
  obtain ⟨Ψ, hΨ, hl, hr⟩ := exists_localInverse (G := fun v => S (F v) + L (U v)) (D := S ∘L D + L ∘L D')
    (((S.analyticAt _).comp hF).add ((L.analyticAt _).comp hU))
    ((S.hasFDerivAt.comp x hF.differentiableAt.hasFDerivAt).add
      (L.hasFDerivAt.comp x hU.differentiableAt.hasFDerivAt))
    ((injective_iff_map_eq_zero _).2 fun v hv => by
      have : D v = 0 := by simpa [hS, hL] using congr(D $hv)
      simpa [this, hL'] using hv)
  simp only [hx, map_zero, zero_add] at hΨ hr
  have hΦ := hΨ.comp (L.analyticAt _)
  have hl : ∀ᶠ v in 𝓝 x, F v = 0 → (Ψ ∘ L) (U v) = v := hl.mono fun v hv e => by simpa [e] using hv
  refine ⟨_, hΦ, hl, ?_⟩
  have hz := eventually_eq_zero hF.hasStrictFDerivAt hx h₁ h₂ (D ∘L S) hS
  rw [← hl.self_of_nhds hx] at hz
  filter_upwards [hΦ.continuousAt.eventually hz, (L.continuous.tendsto _).eventually hr] with z hz e
  have hz : F (Ψ (L z)) = 0 := hz (by simpa [hL] using congr(D $e))
  refine ⟨hz, fun hs => ?_⟩
  have (w : W) : D' (L w) = w := by obtain ⟨v, hv, rfl⟩ := hs w; rw [hL' v hv]
  simpa [hz, this] using congr(D' $e)

end analysis

variable {k A : Type*} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {n : Type*}

def nhdsPoint (x : A →ₐ[k] ℂ) : Filter (A →ₐ[k] ℂ) := comap (⇑) (𝓝 (x : A → ℂ))

theorem tendsto_nhdsPoint {α : Type*} {l : Filter α} {y : α → A →ₐ[k] ℂ} {x : A →ₐ[k] ℂ} :
    Tendsto y l (nhdsPoint x) ↔ ∀ a, Tendsto (fun i => y i a) l (𝓝 (x a)) :=
  tendsto_comap_iff.trans tendsto_pi_nhds

theorem self_of_nhdsPoint {x : A →ₐ[k] ℂ} {Q : (A →ₐ[k] ℂ) → Prop} (h : ∀ᶠ y in nhdsPoint x, Q y) : Q x :=
  (eventually_comap.1 h).self_of_nhds x rfl

def tangentSpace (x : A →ₐ[k] ℂ) : Submodule ℂ (A →ₗ[k] ℂ) where
  carrier := {δ | ∀ a b, δ (a * b) = x a * δ b + x b * δ a}
  zero_mem' := by simp
  add_mem' h h' a b := by simp only [LinearMap.add_apply, h a b, h' a b]; ring
  smul_mem' c δ h a b := by simp only [LinearMap.smul_apply, h a b, smul_eq_mul]; ring

theorem mem_tangentSpace {x : A →ₐ[k] ℂ} {δ : A →ₗ[k] ℂ} :
    δ ∈ tangentSpace x ↔ ∀ a b, δ (a * b) = x a * δ b + x b * δ a := .rfl

theorem eq_zero_of_span {x : A →ₐ[k] ℂ} {δ : A →ₗ[k] ℂ} (hδ : δ ∈ tangentSpace x) {S : Set A}
    (hS : Submodule.span A (KaehlerDifferential.D k A '' S) = ⊤) (h : ∀ a ∈ S, δ a = 0) : δ = 0 := by
  algebraize [x.toRingHom]
  have : (Derivation.mk' δ hδ).liftKaehlerDifferential = 0 :=
    LinearMap.ext_on hS (by rintro _ ⟨a, ha, rfl⟩; exact (Derivation.liftKaehlerDifferential_comp_D ..).trans (h a ha))
  ext a
  exact (Derivation.liftKaehlerDifferential_comp_D (.mk' δ hδ) a).symm.trans congr($this _)

structure AreCoordinates (x : A →ₐ[k] ℂ) (u : n → A) : Prop where
  eq_zero : ∀ δ ∈ tangentSpace x, (∀ i, δ (u i) = 0) → δ = 0
  exists_eq : ∀ w : n → ℂ, ∃ δ ∈ tangentSpace x, ∀ i, δ (u i) = w i

theorem areCoordinates_of_basis (x : A →ₐ[k] ℂ) {u : n → A} (b : Module.Basis n A Ω[A⁄k])
    (h : ∀ i, b i = KaehlerDifferential.D k A (u i)) : AreCoordinates x u := by
  refine ⟨fun δ hδ e => eq_zero_of_span hδ ?_ (Set.forall_mem_range.2 e), fun w => ?_⟩
  · rw [← Set.range_comp, ← b.span_eq, funext h]
    rfl
  algebraize [x.toRingHom]
  let D := (b.constr ℕ w).compDer (KaehlerDifferential.D k A)
  exact ⟨D, D.leibniz, fun i => (congrArg (b.constr ℕ w) (h i)).symm.trans (b.constr_basis ..)⟩

theorem exists_areCoordinates [Finite n] {x : A →ₐ[k] ℂ} {u : n → A}
    (h : ∀ δ ∈ tangentSpace x, (∀ i, δ (u i) = 0) → δ = 0) : ∃ S : Set n, AreCoordinates x fun i : S => u i := by
  classical
  obtain ⟨S, hS⟩ := exists_minimal_of_wellFoundedLT
    (fun S : Set n => ∀ δ ∈ tangentSpace x, (∀ i ∈ S, δ (u i) = 0) → δ = 0) ⟨.univ, by simpa using h⟩
  refine ⟨S, fun δ hδ e => hS.1 δ hδ fun i hi => e ⟨i, hi⟩, fun w => ?_⟩
  have (i : S) : ∃ δ ∈ tangentSpace x, (∀ j ∈ S \ {i.1}, δ (u j) = 0) ∧ δ (u i) ≠ 0 := by
    by_contra! H
    exact (hS.2 (y := S \ {i.1}) (fun δ hδ e => hS.1 δ hδ fun j hj =>
      if h : j = i then h ▸ H δ hδ e else e j ⟨hj, h⟩) (fun _ h => h.1) i.2).2 rfl
  choose δ hδ h₀ h₁ using this
  have := Fintype.ofFinite S
  refine ⟨∑ i, (w i / δ i (u i)) • δ i, sum_mem fun i _ => Submodule.smul_mem _ _ (hδ i), fun i => ?_⟩
  rw [LinearMap.sum_apply, Fintype.sum_eq_single i fun j hj => by
    simp [h₀ j i ⟨i.2, fun e => hj (Subtype.ext e).symm⟩]]
  exact div_mul_cancel₀ _ (h₁ i)

section presentation
variable {N : ℕ} {π : MvPolynomial (Fin N) k →ₐ[k] A} {v₀ : Fin N → ℂ}

theorem analyticAt_aeval (q : MvPolynomial (Fin N) k) (v : Fin N → ℂ) : AnalyticAt ℂ (aeval · q) v :=
  .aeval_mvPolynomial (analyticAt_pi_iff.1 analyticAt_id) q

theorem aeval_comp_X (π : MvPolynomial (Fin N) k →ₐ[k] A) (x : A →ₐ[k] ℂ) (q) :
    aeval (fun i => x (π (X i))) q = x (π q) := congr($(aeval_unique (x.comp π)) q).symm

variable (k) in
def direction (v₀ v : Fin N → ℂ) : MvPolynomial (Fin N) k →ₗ[k] ℂ where
  toFun q := fderiv ℂ (aeval · q) v₀ v
  map_add' a b := by
    simp [fderiv_fun_add (analyticAt_aeval a v₀).differentiableAt (analyticAt_aeval b v₀).differentiableAt]
  map_smul' c a := by
    simp [Algebra.smul_def, fderiv_const_mul (analyticAt_aeval a v₀).differentiableAt]

theorem direction_mul (v : Fin N → ℂ) (a b : MvPolynomial (Fin N) k) :
    direction k v₀ v (a * b) = aeval v₀ a * direction k v₀ v b + aeval v₀ b * direction k v₀ v a := by
  simp [direction,
    fderiv_fun_mul (analyticAt_aeval a v₀).differentiableAt (analyticAt_aeval b v₀).differentiableAt]

theorem direction_X (v : Fin N → ℂ) (i) : direction k v₀ v (X i) = v i := by
  simp [direction, (hasFDerivAt_apply (𝕜 := ℂ) i v₀).fderiv]

theorem fderiv_aeval [Fintype n] (f : n → MvPolynomial (Fin N) k) (v : Fin N → ℂ) :
    fderiv ℂ (fun v j => aeval v (f j)) v₀ v = fun j => direction k v₀ v (f j) := by
  rw [fderiv_pi fun j => (analyticAt_aeval (f j) v₀).differentiableAt]
  rfl

theorem direction_eq {x : A →ₐ[k] ℂ} (hx : ∀ q, aeval v₀ q = x (π q)) {δ : A →ₗ[k] ℂ}
    (hδ : δ ∈ tangentSpace x) (q) : direction k v₀ (fun i => δ (π (X i))) q = δ (π q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    have : δ 1 = 0 := by simpa using hδ 1 1
    simp [direction, Algebra.algebraMap_eq_smul_one (A := A), this]
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => rw [direction_mul, map_mul, hδ, hx, hx, ha, direction_X]

theorem exists_tangent (hπ : Function.Surjective π) {f : n → MvPolynomial (Fin N) k}
    (hf : Ideal.span (Set.range f) = RingHom.ker π) {x : A →ₐ[k] ℂ} (hx : ∀ q, aeval v₀ q = x (π q))
    {v : Fin N → ℂ} (hv : ∀ j, direction k v₀ v (f j) = 0) :
    ∃ δ ∈ tangentSpace x, ∀ q, δ (π q) = direction k v₀ v q := by
  have h₀ (q) (hq : q ∈ Ideal.span (Set.range f)) : direction k v₀ v q = 0 := by
    induction hq using Submodule.span_induction with
    | mem _ h => exact h.elim fun j e => e ▸ hv j
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul a b hb e => simp [direction_mul, e, hx, show π b = 0 from hf.le hb]
  obtain ⟨σ, hσ⟩ := π.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have e (q) : (direction k v₀ v ∘ₗ σ) (π q) = direction k v₀ v q :=
    LinearMap.sub_mem_ker_iff.1 (h₀ _ (hf.ge ((RingHom.sub_mem_ker_iff π).2 congr($hσ (π q)))))
  exact ⟨_, hπ.forall₂.2 fun a b => by rw [← map_mul, e, e, e, direction_mul, hx, hx], e⟩

theorem exists_firstOrder [Algebra.FormallySmooth k A] [Fintype n] (hπ : Function.Surjective π)
    {f : n → MvPolynomial (Fin N) k} (hf : Ideal.span (Set.range f) = RingHom.ker π) {x : A →ₐ[k] ℂ}
    (hx : ∀ q, aeval v₀ q = x (π q)) :
    ∃ r : (Fin N → ℂ) → Fin N → ℂ, (fun v => v - r v) =O[𝓝 v₀] (fun v j => aeval v (f j)) ∧
      (fun v j => aeval (r v) (f j)) =o[𝓝 v₀] fun v j => aeval v (f j) := by
  let F (v : Fin N → ℂ) := ‖fun j => aeval v (f j)‖
  have h₁ (q) (hq : q ∈ Ideal.span (Set.range f)) : (aeval · q) =O[𝓝 v₀] F := by
    induction hq using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      exact (isBigO_pi.1 (isBigO_refl (fun v j => aeval v (f j)) (𝓝 v₀)) j).norm_right
    | zero => simpa using isBigO_zero _ _
    | add _ _ _ _ ha hb => simpa using ha.add hb
    | smul a b _ hb => simpa using ((analyticAt_aeval a v₀).continuousAt.isBigO_one ℝ).mul hb
  have h₂ (q) (hq : q ∈ RingHom.ker π ^ 2) : (aeval · q) =o[𝓝 v₀] F := by
    rw [sq] at hq
    refine Submodule.mul_induction_on hq (fun a (ha : π a = 0) b hb => ?_) fun a b ha hb => ?_
    · have := (analyticAt_aeval a v₀).continuousAt.tendsto
      rw [hx, ha, map_zero, ← isLittleO_one_iff ℝ] at this
      simpa using this.mul_isBigO (h₁ b (hf.ge hb))
    · simpa using ha.add hb
  obtain ⟨σ, hσ⟩ := (Algebra.FormallySmooth.iff_split_surjection π hπ).1 ‹_›
  choose r hr using fun i => Ideal.Quotient.mk_surjective (σ (π (X i)))
  have e : (Ideal.Quotient.mkₐ k _).comp (aeval r) = σ.comp π :=
    algHom_ext fun i => by rw [AlgHom.comp_apply, aeval_X]; exact hr i
  refine ⟨fun v i => aeval v (r i), .of_norm_right (isBigO_pi.2 fun i => ?_),
    .of_norm_right (isLittleO_pi.2 fun j => ?_)⟩
  · have : π (r i) = π (X i) := (congrArg π.kerSquareLift (hr i)).trans congr($hσ _)
    exact (h₁ (X i - r i) (hf.ge (by simp [this]))).congr_left (by simp)
  · refine (h₂ (aeval r (f j)) (Ideal.Quotient.eq_zero_iff_mem.1 ?_)).congr_left fun v => comp_aeval_apply ..
    have : π (f j) = 0 := hf.le (Ideal.subset_span ⟨j, rfl⟩)
    exact congr($e (f j)).trans ((congrArg σ this).trans (map_zero σ))

theorem exists_point (hπ : Function.Surjective π) {f : n → MvPolynomial (Fin N) k}
    (hf : Ideal.span (Set.range f) = RingHom.ker π) (v : Fin N → ℂ) (hv : (fun j => aeval v (f j)) = 0) :
    ∃ y : A →ₐ[k] ℂ, ∀ q, y (π q) = aeval v q := by
  have : RingHom.ker π ≤ RingHom.ker (aeval v) :=
    hf.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => RingHom.mem_ker.2 (congrFun hv j)))
  exact ⟨π.liftOfSurjective hπ (aeval v) this, π.liftOfSurjective_apply hπ (aeval v) this⟩

theorem aeval_equations {f : n → MvPolynomial (Fin N) k} (hf : Ideal.span (Set.range f) = RingHom.ker π)
    (x : A →ₐ[k] ℂ) : (fun j => aeval (fun i => x (π (X i))) (f j)) = 0 := funext fun j => by
  rw [aeval_comp_X, RingHom.mem_ker.1 (hf.le (Ideal.subset_span ⟨j, rfl⟩)), map_zero, Pi.zero_apply]

theorem exists_solution [Algebra.FormallySmooth k A] [Fintype n] (hπ : Function.Surjective π) {m : ℕ}
    {f : Fin m → MvPolynomial (Fin N) k} (hf : Ideal.span (Set.range f) = RingHom.ker π) {x : A →ₐ[k] ℂ}
    {u : n → A} (h : ∀ δ ∈ tangentSpace x, (∀ i, δ (u i) = 0) → δ = 0) :
    ∃ Φ : (n → ℂ) → Fin N → ℂ, AnalyticAt ℂ Φ (fun i => x (u i)) ∧
      (∀ᶠ y in nhdsPoint x, (Φ fun i => y (u i)) = fun i => y (π (X i))) ∧ ∀ᶠ z in 𝓝 fun i => x (u i),
        (fun j => aeval (Φ z) (f j)) = 0 ∧ (AreCoordinates x u → ∀ i, ∃ q, π q = u i ∧ aeval (Φ z) q = z i) := by
  choose U hU using fun i => hπ (u i)
  have hx := aeval_comp_X π x
  obtain ⟨r, h₁, h₂⟩ := exists_firstOrder hπ hf hx
  have H := exists_parametrisation (x := fun i => x (π (X i))) (F := fun v j => aeval v (f j))
    (U := fun v i => aeval v (U i)) (r := r) (.pi fun j => analyticAt_aeval (f j) _)
    (.pi fun i => analyticAt_aeval (U i) _) (aeval_equations hf x) h₁ h₂
  simp only [fderiv_aeval, hx, hU] at H
  obtain ⟨Φ, hΦ, hl, hr⟩ := H fun v hF hv => by
    obtain ⟨δ, hδ, e⟩ := exists_tangent (v := v) hπ hf hx fun j => congrFun hF j
    have h₀ := h δ hδ fun i => by rw [← hU, e]; exact congrFun hv i
    exact funext fun i => by simpa [h₀, direction_X] using (e (X i)).symm
  refine ⟨Φ, hΦ, ?_, hr.mono fun z hz => ⟨hz.1, fun hu i => ⟨U i, hU i, congrFun (hz.2 fun w => ?_) i⟩⟩⟩
  · have : Tendsto (fun (y : A →ₐ[k] ℂ) i => y (π (X i))) (nhdsPoint x) (𝓝 fun i => x (π (X i))) :=
      tendsto_pi_nhds.2 fun i => (tendsto_nhdsPoint (y := fun y => y)).1 tendsto_id _
    filter_upwards [this.eventually hl] with y hy
    simpa only [aeval_comp_X, hU] using hy (aeval_equations hf y)
  obtain ⟨δ, hδ, e⟩ := hu.exists_eq w
  have hf₀ (j) : π (f j) = 0 := hf.le (Ideal.subset_span ⟨j, rfl⟩)
  exact ⟨fun i => δ (π (X i)), by simp [direction_eq hx hδ, hf₀, hU, e, Pi.zero_def]⟩

end presentation

variable [Algebra.Smooth k A] [Fintype n] {x : A →ₐ[k] ℂ} {u : n → A}

theorem exists_retraction (h : ∀ δ ∈ tangentSpace x, (∀ i, δ (u i) = 0) → δ = 0) :
    ∃ Φ : (n → ℂ) → A →ₐ[k] ℂ, (∀ᶠ y in nhdsPoint x, (Φ fun i => y (u i)) = y) ∧
      ∀ᶠ z in 𝓝 fun i => x (u i), (∀ a, AnalyticAt ℂ (Φ · a) z) ∧ (AreCoordinates x u → ∀ i, Φ z (u i) = z i) := by
  obtain ⟨N, π, hπ, hfg⟩ := Algebra.FinitePresentation.out (R := k) (A := A)
  obtain ⟨m, f, hf⟩ : ∃ (m : ℕ) (f : Fin m → _), Ideal.span (Set.range f) = RingHom.ker π :=
    Submodule.fg_iff_exists_fin_generating_family.1 hfg
  obtain ⟨Φ, hΦ, hl, hr⟩ := exists_solution hπ hf h
  have : Nonempty (A →ₐ[k] ℂ) := ⟨x⟩
  choose! y hy using exists_point hπ hf
  refine ⟨fun z => y (Φ z), hl.mono fun z hz => AlgHom.ext (hπ.forall.2 fun q => ?_), ?_⟩
  · simp only [hz]
    rw [hy _ (aeval_equations hf z), aeval_comp_X]
  filter_upwards [hr.eventually_nhds, hΦ.eventually_analyticAt] with z hz hΦ
  refine ⟨hπ.forall.2 fun q => ?_, fun hu i => ?_⟩
  · exact (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 hΦ) q).congr
      (hz.mono fun w hw => (hy (Φ w) hw.1 q).symm)
  · obtain ⟨q, hq, e⟩ := hz.self_of_nhds.2 hu i
    rw [← hq, hy _ hz.self_of_nhds.1, e]

theorem AreCoordinates.exists_chart (h : AreCoordinates x u) :
    ∃ Φ : (n → ℂ) → A →ₐ[k] ℂ, (∀ᶠ y in nhdsPoint x, (Φ fun i => y (u i)) = y) ∧
      ∀ᶠ z in 𝓝 fun i => x (u i), (∀ a, AnalyticAt ℂ (Φ · a) z) ∧ ∀ i, Φ z (u i) = z i :=
  (exists_retraction h.eq_zero).imp fun _ e => ⟨e.1, e.2.mono fun _ e => ⟨e.1, e.2 h⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Hecke.SmoothPoints
