import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Markings.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
open Function Polynomial

open AnabelianReciprocityLaw.Layers.Places

variable {k Ω k' Ω' : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Field k'] [Field Ω']
  [Algebra k'[X] Ω']

def Semilinear (σ : k →+* k') (J : Ω →+* Ω') : Prop :=
  ∀ p : k[X], J (algebraMap _ _ p) = algebraMap _ _ (p.map σ)

variable {σ : k →+* k'} {J J' : Ω →+* Ω'} {V : ValuationSubring Ω'}

theorem Semilinear.map_coordinate (h : Semilinear σ J) (z : Option k) :
    J (coordinate Ω z) = coordinate Ω' (z.map σ) := by
  cases z <;> simp [coordinate, h _]

theorem Semilinear.liesOver_comap (h : Semilinear σ J) {z : Option k} (hV : LiesOver V (z.map σ)) :
    LiesOver (V.comap J) z :=
  ⟨fun c => by simpa [h _] using hV.constants (σ c),
    by rw [valuation_comap_lt_one_iff, h.map_coordinate]; exact hV.vanishes⟩

variable [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]

theorem Semilinear.exists_eq (h : Semilinear σ J) (h' : Semilinear σ J') :
    ∃ δ : Ω ≃ₐ[RatFunc k] Ω, ∀ x, J' x = J (δ x) := by
  algebraize [J, J.comp (algebraMap (RatFunc k) Ω)]
  have : J'.comp (algebraMap (RatFunc k) Ω) = J.comp (algebraMap (RatFunc k) Ω) :=
    IsFractionRing.ringHom_ext (A := k[X]) fun p => by
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, h _, h' _]
  let f : Ω →ₐ[RatFunc k] Ω' := ⟨J', RingHom.congr_fun this⟩
  exact ⟨f.restrictNormal' Ω, fun x => (f.restrictNormal_commutes Ω x).symm⟩

variable [Algebra (RatFunc k') Ω'] [IsScalarTower k'[X] (RatFunc k') Ω'] [IsAlgClosure (RatFunc k') Ω']

variable (Ω Ω') in
theorem exists_semilinear (σ : k →+* k') : ∃ J : Ω →+* Ω', Semilinear σ J := by
  have := IsAlgClosure.isAlgClosed (RatFunc k') (K := Ω')
  have h : Injective ((algebraMap k'[X] Ω').comp (mapRingHom σ)) :=
    algebraMap_injective.comp (map_injective σ σ.injective)
  let _ := (IsFractionRing.lift (K := RatFunc k) h).toAlgebra
  let J : Ω →ₐ[RatFunc k] Ω' := IsAlgClosed.lift
  refine ⟨J, fun p => ?_⟩
  rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) Ω]
  exact (J.commutes _).trans (IsFractionRing.lift_algebraMap h p)

theorem Semilinear.bijective (h : Semilinear σ J) (hσ : Surjective σ) : Bijective J := by
  let τ := RingEquiv.ofBijective σ ⟨σ.injective, hσ⟩
  have hτ : σ.comp (τ.symm : k' →+* k) = .id k' := τ.comp_symm
  obtain ⟨I, hI⟩ := exists_semilinear Ω' Ω (τ.symm : k' →+* k)
  obtain ⟨δ, hδ⟩ := Semilinear.exists_eq (σ := .id k') (J := J.comp I) (J' := .id Ω')
    (fun p => by simp [hI _, h _, map_map, hτ]) fun p => by simp
  exact ⟨J.injective, fun x => ⟨_, (hδ x).symm⟩⟩

theorem Semilinear.exists_restrict (h : Semilinear σ J) :
    ∃ r : (Ω' ≃ₐ[RatFunc k'] Ω') →ₜ* (Ω ≃ₐ[RatFunc k] Ω), ∀ γ x, J (r γ x) = γ (J x) := by
  have (γ : Ω' ≃ₐ[RatFunc k'] Ω') : ∃ δ : Ω ≃ₐ[RatFunc k] Ω, ∀ x, γ (J x) = J (δ x) :=
    h.exists_eq (J' := (γ : Ω' →+* Ω').comp J) fun p => by simp [h _]
  choose r hr using this
  let f := MonoidHom.mk' r fun γ δ => AlgEquiv.ext fun x => J.injective (by simp [← hr])
  refine ⟨⟨f, continuous_of_continuousAt_one f fun U hU => ?_⟩, fun γ x => (hr γ x).symm⟩
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, _, hE⟩ := hU
  let b := Module.finBasis (RatFunc k) E
  rw [Filter.mem_map]
  filter_upwards [Filter.eventually_all.2 fun i =>
    (isLocallyConstant_apply (F := RatFunc k') (J (b i))).eventually_eq 1] with γ hγ
  exact hE (LinearMap.congr_fun (b.ext (f₁ := (r γ).toLinearMap ∘ₗ E.val.toLinearMap)
    (f₂ := E.val.toLinearMap) fun i => J.injective ((hr γ _).symm.trans (hγ i))))

def Semilinear.restrict (h : Semilinear σ J) : (Ω' ≃ₐ[RatFunc k'] Ω') →ₜ* (Ω ≃ₐ[RatFunc k] Ω) :=
  h.exists_restrict.choose

@[simp] theorem Semilinear.apply_restrict (h : Semilinear σ J) (γ : Ω' ≃ₐ[RatFunc k'] Ω') (x : Ω) :
    J (h.restrict γ x) = γ (J x) := h.exists_restrict.choose_spec γ x

theorem Semilinear.restrict_mem_inertiaAt (h : Semilinear σ J) {γ} (hγ : γ ∈ inertiaAt k' V) :
    h.restrict γ ∈ inertiaAt k (V.comap J) := fun x hx => by
  simpa [valuation_comap_lt_one_iff] using hγ (J x) hx

variable [IsAlgClosed k]

theorem Semilinear.restrict_mem_inertiaOff (h : Semilinear σ J) {S : Set (Option k)} {S' : Set (Option k')}
    (hS : ∀ z ∈ S, z.map σ ∈ S') {γ} (hγ : γ ∈ inertiaOff Ω' S') : h.restrict γ ∈ inertiaOff Ω S := by
  refine inertiaOff_le (H := (inertiaOff Ω S).comap h.restrict.toMonoidHom)
    ((Subgroup.isClosed_topologicalClosure _).preimage h.restrict.continuous) (fun w hw V hV γ hγ => ?_) hγ
  have hγ := h.restrict_mem_inertiaAt hγ
  change h.restrict γ ∈ inertiaOff Ω S
  by_cases top : V.comap J = ⊤
  · rw [top] at hγ
    convert (inertiaOff Ω S).one_mem
    exact AlgEquiv.ext fun x => by simpa [valuation_lt_one_iff, sub_eq_zero] using hγ x
  obtain ⟨z, hz⟩ := exists_point top fun c : k => by simpa [h _] using hV.constants (σ c)
  obtain rfl : w = z.map σ := hV.unique
    ⟨hV.constants, by rw [← h.map_coordinate, ← valuation_comap_lt_one_iff]; exact hz.vanishes⟩
  exact inertiaAt_subset_inertiaOff (mt (hS z) hw) hz hγ

attribute [local instance] Polynomial.algebra in
theorem Semilinear.restrict_surjective [CharZero k] [CharZero k'] (h : Semilinear σ J) :
    Surjective h.restrict := by
  let H : ClosedSubgroup (Ω ≃ₐ[RatFunc k] Ω) :=
    ⟨h.restrict.toMonoidHom.range, (isCompact_range h.restrict.continuous).isClosed⟩
  refine fun δ => (InfiniteGalois.fixingSubgroup_fixedField H).le fun ⟨x, hx⟩ => ?_
  obtain ⟨p, hp, hpx⟩ := exists_integral_multiple k x
  suffices ∃ q : k[X], algebraMap k[X] Ω p * x = algebraMap k[X] Ω q by
    obtain ⟨q, hq⟩ := this
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap_injective (Ω := Ω))).2 hp)
      (.trans (by simpa using congrArg δ hq) hq.symm)
  have comm : (algebraMap k'[X] Ω').comp (mapRingHom σ) = J.comp (algebraMap k[X] Ω) :=
    RingHom.ext fun p => (h p).symm
  obtain ⟨f, hf⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := RatFunc k')
    (J (algebraMap k[X] Ω p * x))).2 fun γ => by
      rw [← h.apply_restrict, map_mul, apply_algebraMap, show h.restrict γ x = x from hx ⟨_, γ, rfl⟩]
  obtain ⟨q, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := k'[X])).1
    (IsIntegral.tower_bot_of_field (hf ▸ hpx.map_of_comp_eq _ J comm))
  rw [← IsScalarTower.algebraMap_apply] at hf
  let _ := σ.toAlgebra
  have hq : IsIntegral k[X] q := by
    obtain ⟨P, hP, root⟩ := hpx
    refine ⟨P, hP, algebraMap_injective (Ω := Ω') ?_⟩
    change algebraMap k'[X] Ω' (P.eval₂ (mapRingHom σ) q) = _
    rw [hom_eval₂, comm, hf, ← hom_eval₂, root, map_zero, map_zero]
  obtain ⟨q, rfl⟩ := (lifts_iff_coeff_lifts (f := σ) q).2 fun i => minpoly.degree_eq_one_iff.1
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (hq.coeff i)))
  exact ⟨q, J.injective (hf.symm.trans (h q).symm)⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
