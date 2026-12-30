import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.GermSpectrum
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.RankOneProjections
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ClopenCover
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace IntegralOverComplexComparison
open ContinuousPolynomialRoots IdempotentClopenBasis SpecMapFunctoriality
variable {T : Type} [TopologicalSpace T] [CHaus T] {Λ : Type} [CommRing Λ]
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.IsIntegral ℂ R]

theorem core (α : R →ₐ[ℂ] C(T, ℂ)) (hsep : ∀ t s : T, t ≠ s → ∃ b, α b t ≠ α b s)
    (hsurj : ∀ ψ : R →ₐ[ℂ] ℂ, ∃ t : T, ∀ b, ψ b = α b t) : AcycMap Λ (specMapOfRingHom₂ α.toRingHom) := by
  intro K hK
  set a : R →+* C(T, ℂ) := α.toRingHom with ha
  set j := specMapOfRingHom₂ a with hj
  have : IsQuasiCompactSeparated (Sp R) := ⟨inferInstance, inferInstance⟩
  have : IsQuasiCompactSeparated (SpecContinuousFunctions T) := ⟨inferInstance, inferInstance⟩
  refine acyc_of_components (R := R) (𝟙 _) (DerivedArrowOver.cartesianArrow j K) ((DerivedArrowOver.cart_isCartesianOfDegree j K).bdd hK) hK ?_
  intro 𝔭 A₁ A₁' i i' fa z sq hpb φ' hφ'
  have hc : φ'.IsCartesianOfDegree := by
    have : (φ'.comp (DerivedArrowOver.cartesianArrow i K) (i' ≫ j) 0 sq.w.symm).IsCartesianOfDegree := by
      rw [hφ']; exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) rfl (by omega)
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ this (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine AcycMap.acyc ?_ hc ((DerivedArrowOver.cart_isCartesianOfDegree i K).bdd hK)
  let B₁ := Localization (idemCompl 𝔭)
  have : IsLocalRing B₁ := idemCompl_local4i 𝔭 (A := ℂ)
  have : Algebra.IsIntegral ℂ B₁ := idemCompl_integral4i 𝔭
  obtain ⟨r, hSH, hr⟩ := sh_fibre4j (algebraMap ℂ B₁) (algebraMap_isIntegral_iff.2 inferInstance)
  let ψ₁ : B₁ →+* ℂ := r.comp (IsLocalRing.residue B₁)
  have hψc : ∀ c : ℂ, ψ₁ (algebraMap ℂ B₁ c) = c := fun c => congrArg (fun g : ℂ →+* ℂ => g c) hr
  let ψ : R →ₐ[ℂ] ℂ :=
    { ψ₁.comp (algebraMap R B₁) with
      commutes' := fun c => by
        change ψ₁ (algebraMap R B₁ (algebraMap ℂ R c)) = c
        rw [← IsScalarTower.algebraMap_apply, hψc] }
  obtain ⟨t, ht⟩ := hsurj ψ
  have ht' : ∀ b, ψ₁ (algebraMap R B₁ b) = a b t := ht
  have hone₁ : ∀ e ∈ idemCompl 𝔭, a e t = 1 := fun e he => by
    have hu : IsUnit (algebraMap R B₁ e) := IsLocalization.map_units B₁ (⟨e, he⟩ : idemCompl 𝔭)
    have h0 : a e t ≠ 0 := by rw [← ht']; exact (hu.map ψ₁).ne_zero
    exact (val_idem α he.1 t).resolve_left h0
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (idemCompl 𝔭) B₁ 𝔭.asIdeal 𝔭.2
    (Set.disjoint_left.2 fun e he h => he.2 h)
  have h𝔭 : ∀ b ∈ 𝔭.asIdeal, a b t = 0 := fun b hb => by
    have h1 : algebraMap R B₁ b ∈ IsLocalRing.maximalIdeal B₁ :=
      IsLocalRing.le_maximalIdeal hp.ne_top (Ideal.mem_map_of_mem _ hb)
    rw [← ht']
    change r (IsLocalRing.residue B₁ _) = 0
    rw [(IsLocalRing.residue_eq_zero_iff _).2 h1, map_zero]
  have hmem : ∀ e : R, IsIdempotentElem e → a e t = 1 → e ∈ idemCompl 𝔭 := fun e h1 h2 =>
    ⟨h1, fun h => by rw [h𝔭 e h] at h2; exact zero_ne_one h2⟩
  let M' : Submonoid C(T, ℂ) := (idemCompl 𝔭).map a
  let G := Localization M'
  let π : C(T, ℂ) →+* G := algebraMap C(T, ℂ) G
  have hone : ∀ e ∈ idemCompl 𝔭, π (a e) = 1 := fun e he => by
    have hu : IsUnit (π (a e)) := IsLocalization.map_units G (⟨a e, e, he, rfl⟩ : M')
    exact (IsIdempotentElem.iff_eq_one_of_isUnit hu).1 ((he.1.map a).map π)
  let ρ : G →+* ℂ := IsLocalization.lift (M := M') (g := evAt t) (by
    rintro ⟨_, e, he, rfl⟩
    have : evAt t (a e) = 1 := hone₁ e he
    change IsUnit (evAt t (a e))
    rw [this]; exact isUnit_one)
  have hρ : ∀ f, ρ (π f) = f t := fun f => IsLocalization.lift_eq _ f
  have hs : Function.Surjective π := fun x => by
    obtain ⟨⟨f, ⟨_, e, he, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M' x
    refine ⟨f, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    change π f * π (a e) = π f
    rw [hone e he, mul_one]
  have hu : ∀ f : C(T, ℂ), f t ≠ 0 → IsUnit (π f) := fun f hf => by
    obtain ⟨e, h1, h2, h3⟩ := exists_idem α hsep t {s | f s ≠ 0}
      ((isOpen_ne_fun f.continuous continuous_const).mem_nhds hf)
    have he : e ∈ idemCompl 𝔭 := hmem e h1 h2
    let f' : C(T, ℂ) := f * a e + (1 - a e)
    have hf' : IsUnit f' := (ContinuousMap.isUnit_iff_forall_ne_zero f').2 fun s => by
      change f s * a e s + (1 - a e s) ≠ 0
      rcases val_idem α h1 s with h | h
      · have : a e s = 0 := h
        simp [this]
      · have h' : a e s = 1 := h
        have hs' : f s ≠ 0 := by
          by_contra h0
          have := h3 s (by simpa using h0)
          rw [show α e s = a e s from rfl, h'] at this
          exact one_ne_zero this
        simp [h', hs']
    have e1 : π f' = π f := by
      simp only [f', map_add, map_mul, map_sub, map_one, hone e he, mul_one, sub_self, add_zero]
    rw [← e1]
    exact hf'.map π
  have hz : ∀ f : C(T, ℂ), (∀ᶠ s in 𝓝 t, f s = 0) → π f = 0 := fun f hf => by
    obtain ⟨e, h1, h2, h3⟩ := exists_idem α hsep t {s | f s = 0} hf
    have he : e ∈ idemCompl 𝔭 := hmem e h1 h2
    have e0 : a e * f = 0 := by
      ext s
      by_cases h : f s = 0
      · simp [h]
      · have := h3 s h
        change a e s * f s = 0
        rw [show a e s = α e s from rfl, this, zero_mul]
    have := congrArg π e0
    rwa [map_mul, hone e he, one_mul, map_zero] at this
  obtain ⟨lh, hSG⟩ := germ_sh t (fun U hU => clopen_basis α hsep t U hU) π ρ hρ hs hu hz
  let β : B₁ →+* G := IsLocalization.map G a (T := M') (fun e he => ⟨e, he, rfl⟩)
  have hβ : β.comp (algebraMap R B₁) = π.comp a := IsLocalization.map_comp _
  have hQ : IsPullback (specMapOfRingHom₂ π) (specMapOfRingHom₂ β) (specMapOfRingHom₂ a) (specMapOfRingHom₂ (algebraMap R B₁)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization a β hβ (idemCompl 𝔭))
  have : IsIso z := hpb.flip.isIso_fst_of_isIso
  have hi : i = z ≫ specMapOfRingHom₂ (algebraMap R B₁) := by simpa using hpb.w
  have hw : i' ≫ specMapOfRingHom₂ a = (fa ≫ z) ≫ specMapOfRingHom₂ (algebraMap R B₁) := by
    rw [Category.assoc, ← hi]; exact sq.w
  let e : A₁' ⟶ Sp G := hQ.lift i' (fa ≫ z) hw
  let e' : Sp G ⟶ A₁' := sq.lift (specMapOfRingHom₂ π) (specMapOfRingHom₂ β ≫ inv z) (by
    rw [hi, Category.assoc, IsIso.inv_hom_id_assoc]; exact hQ.w)
  have he : e ≫ specMapOfRingHom₂ β = fa ≫ z := hQ.lift_snd _ _ _
  have : IsIso e := ⟨⟨e', sq.hom_ext (by simp [e, e']) (by simp [e, e']; try (rw [← Category.assoc, he]; simp)),
    hQ.hom_ext (by simp [e, e']) (by simp [e, e'])⟩⟩
  have hfa : fa = e ≫ specMapOfRingHom₂ β ≫ inv z := by
    rw [← Category.assoc, he, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hρβ : ρ.comp β = ψ₁ := IsLocalization.ringHom_ext (idemCompl 𝔭) (RingHom.ext fun b => by
    have h1 : β (algebraMap R B₁ b) = π (a b) := congrArg (fun g : R →+* G => g b) hβ
    change ρ (β (algebraMap R B₁ b)) = ψ₁ (algebraMap R B₁ b)
    rw [h1, hρ, ht'])
  have h2 : AcycMap Λ (specMapOfRingHom₂ β) := by
    refine am_cancel4i (acyc_local ρ) ?_
    rw [specMap_comp₁₄, hρβ]
    exact acycMap_sh B₁ r
  rw [hfa]
  exact am_comp4i (acycMap_of_isIso e) (am_comp4i h2 (acycMap_of_isIso _))
end IntegralOverComplexComparison

theorem comparisonIntegralOverComplex_holds (Λ : Type) [CommRing Λ] : ComparisonIntegralOverComplex Λ := by
  intro X f _ T _ _ ε h
  have hX : IsAffine X := isAffine_of_isAffineHom f
  let e := X.isoSpec
  obtain ⟨a, ha⟩ := SpecMapFunctoriality.exists_ringHom_specMap_eq (R := Γ(X, ⊤)) (ε ≫ e.hom)
  obtain ⟨φ, hφ⟩ := SpecMapFunctoriality.exists_ringHom_specMap_eq (S := Γ(X, ⊤)) (e.inv ≫ f)
  let _ : Algebra ℂ Γ(X, ⊤) := φ.toAlgebra
  have hint : Algebra.IsIntegral ℂ Γ(X, ⊤) := by
    have : IsIntegralHom (specMapOfRingHom₂ φ) := by rw [hφ]; infer_instance
    exact ⟨(IsIntegralHom.SpecMap_iff).1 this⟩
  have hcomp : a.comp φ = algebraMap ℂ C(T, ℂ) := by
    apply SpecMapFunctoriality.specMap_injective₈
    rw [← SpecMapFunctoriality.specMap_comp₁₄, ha, hφ, Category.assoc, e.hom_inv_id_assoc, h.ovr]
    rfl
  let α : Γ(X, ⊤) →ₐ[ℂ] C(T, ℂ) :=
    { a with commutes' := fun c => congrArg (fun g : ℂ →+* C(T, ℂ) => g c) hcomp }
  have hε : ε = specMapOfRingHom₂ a ≫ e.inv := by rw [ha]; simp
  have hev : ∀ t : T, evalPoint t ≫ specMapOfRingHom₂ a = specMapOfRingHom₂ ((ContinuousPolynomialRoots.evAt t).comp a) := fun t => by
    unfold evalPoint
    rw [SpecMapFunctoriality.specMap_comp₁₄]
  have hsep : ∀ t s : T, t ≠ s → ∃ b, α b t ≠ α b s := fun t s hts => by
    by_contra hn
    refine hts (h.inj t s ?_)
    have : (ContinuousPolynomialRoots.evAt t).comp a = (ContinuousPolynomialRoots.evAt s).comp a :=
      RingHom.ext fun b => by_contra fun hb => hn ⟨b, hb⟩
    rw [hε, ← Category.assoc, ← Category.assoc, hev, hev, this]
  have hsurj : ∀ ψ : Γ(X, ⊤) →ₐ[ℂ] ℂ, ∃ t : T, ∀ b, ψ b = α b t := fun ψ => by
    have hx : (specMapOfRingHom₂ ψ.toRingHom ≫ e.inv) ≫ f = 𝟙 _ := by
      rw [Category.assoc, ← hφ, SpecMapFunctoriality.specMap_comp₁₄]
      have : ψ.toRingHom.comp φ = RingHom.id ℂ := RingHom.ext fun c => ψ.commutes c
      rw [this]
      exact Spec.map_id _
    obtain ⟨t, ht⟩ := h.surj ⟨_, hx⟩
    refine ⟨t, fun b => ?_⟩
    have h1 : specMapOfRingHom₂ ((ContinuousPolynomialRoots.evAt t).comp a) = specMapOfRingHom₂ ψ.toRingHom := by
      rw [← hev, ha, ← Category.assoc, ht, Category.assoc, e.inv_hom_id]
      exact Category.comp_id _
    have := SpecMapFunctoriality.specMap_injective₈ h1
    exact (congrArg (fun g : Γ(X, ⊤) →+* ℂ => g b) this).symm
  have hcore : AcycMap Λ (specMapOfRingHom₂ a) := IntegralOverComplexComparison.core α hsep hsurj
  rw [hε]
  exact am_comp4i hcore (acycMap_of_isIso _)
end UniformisedCohomology
