import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Markings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology Markings
open scoped unitInterval

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] [IsAlgClosed k] [CharZero k]
  {k' Ω' : Type} [Field k'] [Field Ω'] [Algebra k'[X] Ω'] [Algebra (RatFunc k') Ω']
  [IsScalarTower k'[X] (RatFunc k') Ω'] [IsAlgClosure (RatFunc k') Ω'] [IsAlgClosed k'] [CharZero k']
  {m n : ℕ} {μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* ProSurface 0 n} {τ τ₁ : k ≃+* k} {e e₁ : Ω ≃+* Ω}
  {α α₁ : Aut (ProSurface 0 n)} {ι : k →+* k'} {J : Ω →+* Ω'} {τ' : k' ≃+* k'} {e' : Ω' ≃+* Ω'}

set_option linter.unusedSectionVars false

variable (μ τ e α) in
structure Acts : Prop where
  semilinear : Semilinear (τ : k →+* k) (e : Ω →+* Ω)
  conj : ∀ γ γ' : Ω ≃ₐ[RatFunc k] Ω, (∀ x, e (γ x) = γ' (e x)) → α (μ γ) = μ γ'

variable (Ω) in
theorem exists_semilinear_equiv (τ : k ≃+* k) : ∃ e : Ω ≃+* Ω, Semilinear (τ : k →+* k) (e : Ω →+* Ω) :=
  have ⟨J, h⟩ := exists_semilinear Ω Ω (τ : k →+* k)
  ⟨.ofBijective J (h.bijective τ.surjective), h⟩

theorem exists_semilinear_extension (he : Semilinear (τ : k →+* k) (e : Ω →+* Ω)) (hJ : Semilinear ι J)
    (h : ∀ x, τ' (ι x) = ι (τ x)) :
    ∃ e' : Ω' ≃+* Ω', Semilinear (τ' : k' →+* k') (e' : Ω' →+* Ω') ∧ ∀ x, e' (J x) = J (e x) := by
  obtain ⟨e', he'⟩ := exists_semilinear_equiv Ω' τ'
  have h₁ : Semilinear (ι.comp (τ : k →+* k)) ((e' : Ω' →+* Ω').comp J) := fun p => by
    rw [RingHom.comp_apply, hJ, he', Polynomial.map_map]
    exact congr(algebraMap _ _ (p.map $(RingHom.ext h)))
  obtain ⟨δ, hδ⟩ := hJ.restrict_surjective.exists.1 <| h₁.exists_eq (J' := J.comp (e : Ω →+* Ω)) fun p => by
    rw [RingHom.comp_apply, he, hJ, Polynomial.map_map]
  exact ⟨δ.toRingEquiv.trans e', fun p => by simpa using he' p, fun x => by simpa using (hδ x).symm⟩

theorem acts_innerAut (δ : Ω ≃ₐ[RatFunc k] Ω) : Acts μ 1 δ.toRingEquiv (inn (μ δ)) :=
  ⟨fun p => by simp [RingAut.one_eq_refl], fun γ γ' h => by
    simp [eq_mul_inv_of_mul_eq (AlgEquiv.ext h : δ * γ = γ' * δ).symm]⟩

theorem eventually_apply_eq (γ : Ω ≃ₐ[RatFunc k] Ω) (x : Ω) : ∀ᶠ δ in 𝓝 γ, δ x = γ x := by
  filter_upwards [((stabilizer_isOpen_of_isIntegral (K := RatFunc k) x).preimage
    (continuous_const_mul γ⁻¹)).mem_nhds (x := γ) (by simp)] with δ h
  exact γ.symm_apply_eq.1 h

namespace Acts

theorem restrict (h : Acts μ τ e α) (γ) : α (μ (h.semilinear.restrict γ)) = μ γ :=
  h.conj _ _ (h.semilinear.apply_restrict γ)

theorem mul (h : Acts μ τ e α) (h₁ : Acts μ τ₁ e₁ α₁) : Acts μ (τ * τ₁) (e * e₁) (α * α₁) :=
  ⟨fun p => (congrArg e (h₁.semilinear p)).trans ((h.semilinear _).trans (by rw [Polynomial.map_map]; rfl)),
    fun γ γ' H => (congrArg α (h₁.conj γ _ fun x =>
      e.injective ((H x).trans (h.semilinear.apply_restrict γ' _).symm))).trans (h.restrict γ')⟩

theorem inv (h : Acts μ τ e α) : Acts μ τ⁻¹ e⁻¹ α⁻¹ := by
  refine ⟨fun p => e.symm_apply_eq.2 ((h.semilinear _).trans (congrArg _ (by ext; simp))).symm, fun γ γ' H => ?_⟩
  rw [← h.conj γ' γ fun x => by simpa using congrArg e (H (e x)).symm, Aut.inv_apply_self]

theorem congr (h : Acts μ τ e α) (hμ : Surjective μ) (H : outer α₁ = outer α) : ∃ e₁, Acts μ τ e₁ α₁ := by
  obtain ⟨δ, rfl⟩ := hμ.exists.1 (outer_eq_outer.1 H)
  exact ⟨_, (acts_innerAut δ).mul h⟩

theorem outer_eq (h : Acts μ τ e α) (h₁ : Acts μ τ e₁ α₁) (hμ : Surjective μ) : outer α₁ = outer α := by
  obtain ⟨δ, hδ⟩ := h.semilinear.exists_eq h₁.semilinear
  obtain rfl : e₁ = e * δ.toRingEquiv := RingEquiv.ext hδ
  have : α₁ = α * inn (μ δ) := Aut.ext <| (hμ.comp h₁.semilinear.restrict_surjective).forall.2
    fun γ => (h₁.restrict γ).trans ((h.mul (acts_innerAut δ)).restrict γ).symm
  simp [this]

theorem comp_iff (h : Acts μ τ e α) (hμ : Surjective μ) (q : ProSurface 0 n →ₜ* ProSurface 0 m) (β) :
    Acts (q.comp μ) τ e β ↔ ∀ x, q (α x) = β (q x) :=
  ⟨fun H => (hμ.comp h.semilinear.restrict_surjective).forall.2 fun γ =>
    (congrArg q (h.restrict γ)).trans (H.restrict γ).symm,
    fun H => ⟨h.semilinear, fun γ γ' e => (H _).symm.trans (congrArg q (h.conj γ γ' e))⟩⟩

theorem comp_restrict (h : Acts μ τ e α) (hJ : Semilinear ι J)
    (he' : Semilinear (τ' : k' →+* k') (e' : Ω' →+* Ω')) (H : ∀ x, e' (J x) = J (e x)) :
    Acts (μ.comp hJ.restrict) τ' e' α :=
  ⟨he', fun γ γ' hγ => h.conj (hJ.restrict γ) (hJ.restrict γ') fun x => J.injective (by simp [← H, hγ])⟩

theorem limit {Y : Type} (U : Ultrafilter Y) {τs : Y → k ≃+* k} {es : Y → Ω ≃+* Ω}
    {αs : Y → Aut (ProSurface 0 n)} (h : ∀ y, Acts μ (τs y) (es y) (αs y))
    (hτ : ∀ x, ∀ᶠ y in U, τs y x = τ x) (hα : Tendsto αs U (𝓝 α)) : ∃ e, Acts μ τ e α := by
  have coefficients {R A : Type} [CommRing R] [CommRing A] {fs : Y → R →+* A} {f : R →+* A}
      (H : ∀ x, ∀ᶠ y in U, fs y x = f x) (p : R[X]) : ∀ᶠ y in U, p.map (fs y) = p.map f := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => filter_upwards [hp, hq] with y hp hq using by simp [hp, hq]
    | monomial i x => exact (H x).mono fun y h => by simp [h]
  let f := (algebraMap k[X] Ω).comp (mapRingHom (τ : k →+* k))
  have hf (p) : ∀ᶠ y in U, (es y : Ω →+* Ω).comp (algebraMap k[X] Ω) p = f p :=
    (coefficients (fs := fun y => (τs y : k →+* k)) (f := τ) hτ p).mono fun y H =>
      ((h y).semilinear p).trans (congrArg _ H)
  have (x : Ω) : ∃ z, ∀ᶠ y in U, es y x = z := by
    obtain ⟨P, hP, hx⟩ := (IsFractionRing.isAlgebraic_iff k[X] (RatFunc k) Ω).2
      (Algebra.IsAlgebraic.isAlgebraic x)
    have roots := finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff (f := f)
      (Markings.algebraMap_injective.comp (Polynomial.map_injective _ τ.injective))).2 hP)
    refine ((U.eventually_exists_mem_iff roots).1 ((coefficients hf P).mono fun y H =>
      ⟨es y x, ?_, rfl⟩)).imp fun _ => And.right
    rw [Set.mem_ofPred_eq, ← H, ← Polynomial.map_map]
    exact IsRoot.map (f := (es y : Ω →+* Ω)) (by simpa using hx)
  choose E hE using this
  have value {x z} (H : ∀ᶠ y in U, es y x = z) : E x = z :=
    have ⟨_, a, b⟩ := ((hE x).and H).exists
    a.symm.trans b
  let J : Ω →+* Ω := .mk' ⟨⟨E, value (by simp)⟩, fun x y => value (((hE x).and (hE y)).mono (by simp +contextual))⟩
    fun x y => value (((hE x).and (hE y)).mono (by simp +contextual))
  have hJ : Semilinear (τ : k →+* k) J := fun p => value (hf p)
  refine ⟨.ofBijective J (hJ.bijective τ.surjective), hJ, fun γ γ' H => ?_⟩
  have : IsGalois (RatFunc k) Ω := {}
  obtain ⟨δ, hδ⟩ : ∃ δ, Tendsto (fun y => (h y).semilinear.restrict γ') U (𝓝 δ) :=
    ⟨_, (U.map fun y => (h y).semilinear.restrict γ').le_nhds_lim⟩
  obtain rfl : δ = γ := AlgEquiv.ext fun x => J.injective <| .trans (value <| by
    filter_upwards [hδ.eventually (eventually_apply_eq δ x), hE x] with y h₁ h₂
    exact h₁ ▸ ((h y).semilinear.apply_restrict γ' x).trans (congrArg γ' h₂)) (H x).symm
  exact tendsto_nhds_unique (hα.eval (((map_continuous μ).tendsto _).comp hδ))
    (tendsto_const_nhds.congr fun y => ((h y).restrict γ').symm)

end Acts

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
