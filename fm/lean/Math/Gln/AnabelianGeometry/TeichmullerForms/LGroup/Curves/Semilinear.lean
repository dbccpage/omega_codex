import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Markings
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Continuity

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
open Function Polynomial

open Markings AnabelianReciprocityLaw.Layers.Places

variable {k Ω k' Ω' G : Type} [Field k] [Field Ω] [Algebra (RatFunc k) Ω] [Group G]

def Induces (μ : (Ω ≃ₐ[RatFunc k] Ω) → Completion G) (e : Ω ≃+* Ω) (φ : Aut (Completion G)) : Prop :=
  ∀ γ γ' : Ω ≃ₐ[RatFunc k] Ω, (∀ x, e (γ x) = γ' (e x)) → φ (μ γ) = μ γ'

variable [Algebra k[X] Ω]

def ActsBy (μ : (Ω ≃ₐ[RatFunc k] Ω) → Completion G) (σ : k ≃+* k) (t : Out (Completion G)) : Prop :=
  ∀ e : Ω ≃+* Ω, Semilinear (σ : k →+* k) (e : Ω →+* Ω) → ∃ φ, outer φ = t ∧ Induces μ e φ

variable [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  [Field k'] [Field Ω'] [Algebra k'[X] Ω'] [Algebra (RatFunc k') Ω'] [IsScalarTower k'[X] (RatFunc k') Ω']
  [IsAlgClosure (RatFunc k') Ω'] {σ : k ≃+* k} {e : Ω ≃+* Ω}
  {μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* Completion G} {φ φ' : Aut (Completion G)}

variable (Ω) in
theorem exists_semilinear_equiv (σ : k ≃+* k) : ∃ e : Ω ≃+* Ω, Semilinear (σ : k →+* k) (e : Ω →+* Ω) :=
  let ⟨e, he⟩ := exists_semilinear Ω Ω (σ : k →+* k)
  ⟨.ofBijective e (he.bijective σ.surjective), he⟩

theorem Induces.inv_apply (h : Induces μ e φ) (he : Semilinear (σ : k →+* k) (e : Ω →+* Ω)) (γ) :
    φ⁻¹ (μ γ) = μ (he.restrict γ) := by
  rw [← h _ γ (he.apply_restrict γ), Aut.inv_apply_self]

theorem Induces.unique (h : Induces μ e φ) (h' : Induces μ e φ') (he : Semilinear (σ : k →+* k) (e : Ω →+* Ω))
    (hμ : Surjective μ) : φ = φ' :=
  inv_injective (Aut.ext (hμ.forall.2 fun γ => (h.inv_apply he γ).trans (h'.inv_apply he γ).symm))

theorem Induces.actsBy (h : Induces μ e φ) (he : Semilinear (σ : k →+* k) (e : Ω →+* Ω)) :
    ActsBy μ σ (outer φ) := fun e' he' => by
  obtain ⟨δ, hδ : ∀ x, e' x = e (δ x)⟩ := he.exists_eq he'
  refine ⟨φ * inn (μ δ), by simp, fun γ γ' hγ => ?_⟩
  simpa using h (δ * γ * δ⁻¹) γ' (δ.surjective.forall.2 fun x => by simpa [hδ] using hγ x)

theorem exists_restriction [IsAlgClosed k] [CharZero k] [CharZero k']
    {i : k →+* k'} {J : Ω →+* Ω'} (hJ : Semilinear i J) {σ' : k' ≃+* k'} {e' : Ω' ≃+* Ω'}
    (he' : Semilinear (σ' : k' →+* k') (e' : Ω' →+* Ω')) (hσ : ∀ x, i (σ x) = σ' (i x))
    (μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* Completion G) : ∃ e : Ω ≃+* Ω, Semilinear (σ : k →+* k) (e : Ω →+* Ω) ∧
      ∀ φ, Induces (μ.comp hJ.restrict) e' φ ↔ Induces μ e φ := by
  obtain ⟨e, he, square⟩ : ∃ e : Ω ≃+* Ω, Semilinear (σ : k →+* k) (e : Ω →+* Ω) ∧ ∀ x, e' (J x) = J (e x) := by
    obtain ⟨e, he⟩ := exists_semilinear_equiv Ω σ
    have h : Semilinear (i.comp (σ : k →+* k)) (J.comp (e : Ω →+* Ω)) := fun p => by
      rw [RingHom.comp_apply, he, hJ, Polynomial.map_map]
    obtain ⟨δ, hδ⟩ := h.exists_eq (J' := (e' : Ω' →+* Ω').comp J) fun p => by
      rw [RingHom.comp_apply, hJ, he', Polynomial.map_map,
        show i.comp (σ : k →+* k) = (σ' : k' →+* k').comp i from RingHom.ext hσ]
    exact ⟨δ.toRingEquiv.trans e, fun p => by simpa using he p, hδ⟩
  have key {γ γ' : Ω' ≃ₐ[RatFunc k'] Ω'} (h : ∀ x, e' (γ x) = γ' (e' x)) (x) :
      e (hJ.restrict γ x) = hJ.restrict γ' (e x) := J.injective (by simp [← square, h])
  refine ⟨e, he, fun φ => ⟨fun h γ => hJ.restrict_surjective.forall.2 fun γ' hγ => ?_, fun h _ _ hγ => h _ _ (key hγ)⟩⟩
  obtain rfl : hJ.restrict (he'.restrict γ') = γ :=
    AlgEquiv.ext fun x => e.injective ((key (he'.apply_restrict γ') x).trans (hγ x).symm)
  exact h _ _ (he'.apply_restrict γ')

variable {K : Type} [Field K] [CharZero K] [Algebra K k] [Normal K k]

variable (K k Ω) in
theorem exists_arithmetic_group : ∃ (_ : Algebra (RatFunc K) Ω) (r : (Ω ≃ₐ[RatFunc K] Ω) →* k ≃ₐ[K] k),
    IsGalois (RatFunc K) Ω ∧ Continuous r ∧ Surjective r ∧
      ∀ s, Semilinear ((r s).toRingEquiv : k →+* k) (s.toRingEquiv : Ω →+* Ω) := by
  let _ := Polynomial.algebra K k
  let _ := ((algebraMap k[X] Ω).comp (algebraMap K[X] k[X])).toAlgebra
  have : IsScalarTower K[X] k[X] Ω := .of_algebraMap_eq' rfl
  have : FaithfulSMul K[X] Ω := (faithfulSMul_iff_algebraMap_injective ..).2
    fun _ _ h => map_injective _ (algebraMap K k).injective (Markings.algebraMap_injective (k := k) (Ω := Ω) h)
  have : Algebra.IsAlgebraic k[X] Ω := (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc k)).2 inferInstance
  have : Algebra.IsAlgebraic K[X] Ω := .trans _ k[X] _
  let _ := RatFunc.liftAlgebra K Ω
  have := RatFunc.isScalarTower_liftAlgebra K Ω
  have : IsAlgClosure (RatFunc K) Ω :=
    ⟨IsAlgClosure.isAlgClosed (RatFunc k), .extendScalars (RatFunc.algebraMap_injective K)⟩
  have poly (p : K[X]) : algebraMap K[X] Ω p = algebraMap k[X] Ω (p.map (algebraMap K k)) := rfl
  let θ : k →+* Ω := (algebraMap k[X] Ω).comp C
  have restrict (s : Ω ≃ₐ[RatFunc K] Ω) : ∃ σ : k ≃ₐ[K] k, ∀ x, θ (σ x) = s (θ x) := by
    have h (x : K) : s (θ (algebraMap K k x)) = θ (algebraMap K k x) := by
      simpa [poly, θ] using apply_algebraMap s (C x)
    algebraize [θ, θ.comp (algebraMap K k)]
    exact ⟨_, (AlgEquiv.ofRingEquiv (R := K) (f := s.toRingEquiv) h).restrictNormal_commutes k⟩
  choose r hr using restrict
  refine ⟨‹_›, .mk' r fun s t => AlgEquiv.ext fun x => θ.injective (by simp [hr]), {}, ?_, fun σ => ?_, fun s => ?_⟩
  · exact continuous_of_isLocallyConstant r fun x =>
      .desc _ θ (by simpa only [comp_def, hr] using isLocallyConstant_apply (F := RatFunc K) (θ x)) θ.injective
  · obtain ⟨e, he⟩ := exists_semilinear_equiv Ω σ.toRingEquiv
    have fix (p : K[X]) : e (algebraMap _ _ p) = algebraMap _ _ p :=
      (he _).trans (congrArg (algebraMap k[X] Ω) (by ext; simp))
    refine ⟨.ofRingEquiv (f := e) fun f => ?_, AlgEquiv.ext fun x => θ.injective ((hr _ x).trans ?_)⟩
    · obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective K[X] f
      simp [← IsScalarTower.algebraMap_apply, fix]
    · simpa [θ] using he (C x)
  · exact RingHom.congr_fun (f := (s : Ω →+* Ω).comp (algebraMap k[X] Ω))
      (g := (algebraMap k[X] Ω).comp (mapRingHom (r s : k →+* k)))
      (ringHom_ext (fun x => by simpa [θ] using (hr s x).symm) (by simpa [poly] using apply_algebraMap s X))

theorem exists_hom_actsBy [Group.FG G] (hμ : Surjective μ) (h : ∀ σ : k ≃ₐ[K] k, ∃ t, ActsBy μ σ.toRingEquiv t) :
    ∃ ι : (k ≃ₐ[K] k) →ₜ* Out (Completion G), ∀ σ t, ActsBy μ σ.toRingEquiv t → ι σ = t := by
  obtain ⟨_, r, _, hc, onto, hr⟩ := exists_arithmetic_group k Ω K
  choose A _ hA using fun s => (h (r s)).choose_spec _ (hr s)
  have value {s t} (ht : ActsBy μ (r s).toRingEquiv t) : outer (A s) = t := by
    obtain ⟨φ, rfl, hφ⟩ := ht _ (hr s)
    rw [(hA s).unique hφ (hr s) hμ]
  have conj (s : Ω ≃ₐ[RatFunc K] Ω) (γ : Ω ≃ₐ[RatFunc k] Ω) (x) : s ((hr s).restrict γ x) = γ (s x) :=
    (hr s).apply_restrict γ x
  have mul (s t) : A (s * t) = A s * A t := (hA _).unique (fun γ γ' hγ => by
    rw [Aut.mul_apply, hA t γ ((hr s).restrict γ') fun x => s.injective ((hγ x).trans (conj s γ' (t x)).symm)]
    exact hA s _ _ (conj s γ')) (hr _) hμ
  have cont : Continuous fun s => (A s)⁻¹ := Aut.continuous_iff.2 <| hμ.forall.2 fun γ => by
    simp only [(hA _).inv_apply (hr _)]
    refine μ.continuous.comp (continuous_of_isLocallyConstant _ fun x => (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_)
    filter_upwards [(isLocallyConstant_apply x).eventually_eq s,
      (isLocallyConstant_apply ((hr s).restrict γ x)).eventually_eq s] with t h₁ h₂
    exact t.injective (by rw [h₂, conj, conj, h₁])
  have one : ActsBy μ (.refl k) (outer 1) :=
    Induces.actsBy (e := .refl Ω) (fun _ _ h => congrArg μ (AlgEquiv.ext h)) (by simp [Semilinear])
  obtain ⟨ι, hι⟩ := exists_factor r hc onto (outer.comp (.mk' A mul)) (continuous_outer.comp (.of_inv cont))
    fun s hs => value (hs ▸ one)
  exact ⟨ι, onto.forall.2 fun s t ht => (hι s).trans (value ht)⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
