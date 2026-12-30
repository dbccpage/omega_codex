import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.Basic

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.SchemesToFields
open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements.FunctionField₂

variable {K : Type} [Field K] {X : Over (Spec (.of K))}

theorem isDomain_of_maximalIdeal_eq_span {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (π : R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {π}) (hπ : π = 0 ∨ IsLeftRegular π) : IsDomain R := by
  classical
  rcases hπ with rfl | hπ
  · rw [Ideal.span_singleton_zero, ← IsLocalRing.isField_iff_maximalIdeal_eq] at hm
    exact hm.isDomain
  have key : ∀ a : R, a ≠ 0 → IsLeftRegular a := by
    intro a ha
    have h : ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a := by
      by_contra! h
      apply ha
      rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top, hm,
        Ideal.mem_iInf]
      intro n
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact (pow_dvd_pow π n.le_succ).trans (h n)
    have h1 : π ^ Nat.find h ∣ a := by
      rcases hn : Nat.find h with _ | n
      · simp
      · simpa using Nat.find_min h (m := n) (by omega)
    obtain ⟨u, hu⟩ := h1
    have hu' : IsUnit u := by
      by_contra h2
      have : u ∈ IsLocalRing.maximalIdeal R := h2
      rw [hm, Ideal.mem_span_singleton] at this
      apply Nat.find_spec h
      rw [pow_succ]
      exact (mul_dvd_mul_left _ this).trans (dvd_of_eq hu.symm)
    rw [hu]
    exact (hπ.pow _).mul hu'.isRegular.left
  have : NoZeroDivisors R := ⟨fun {a b} h => by
    by_cases ha : a = 0
    · exact .inl ha
    · exact .inr (key a ha (by simpa using h))⟩
  exact NoZeroDivisors.to_isDomain R

theorem atPrime_of_etale {A B : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] (q : Ideal B) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsPrincipalIdealRing (Localization.AtPrime q) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let p := q.under A
  let := Localization.AtPrime.algebraOfLiesOver p q
  have h := ((Algebra.isUnramifiedAt_iff_map_eq A p q).1 inferInstance).2
  obtain ⟨π, hπ⟩ := (IsPrincipalIdealRing.principal p).principal
  rw [hπ, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton] at h
  have : Module.Flat A (Localization.AtPrime q) := Module.Flat.trans A B _
  have hd : IsDomain (Localization.AtPrime q) := by
    refine isDomain_of_maximalIdeal_eq_span _ h.symm ?_
    by_cases h0 : π = 0
    · exact .inl (by rw [h0, map_zero])
    · right
      have := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Localization.AtPrime q) (mem_nonZeroDivisors_of_ne_zero h0)
      intro a b hab
      apply this
      simpa [Algebra.smul_def] using hab
  refine ⟨hd, ?_⟩
  have hp : (IsLocalRing.maximalIdeal (Localization.AtPrime q)).IsPrincipal := ⟨⟨_, h.symm⟩⟩
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime q)).out 5 1).1 hp

theorem preirreducibleSpace_of_local {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    (h : ∀ x : T, ∃ V : Set T, IsOpen V ∧ x ∈ V ∧ IsPreirreducible V) : PreirreducibleSpace T := by
  have : ExtremallyDisconnected T := ⟨fun U hU => isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨V, hV, hxV, hi⟩ := h x
    refine ⟨V, (subset_closure_inter_of_isPreirreducible_of_isOpen hi hU (mem_closure_iff.1 hx V hV hxV)).trans
      (closure_mono Set.inter_subset_right), hV, hxV⟩⟩
  exact ExtremallyDisconnected.toPreirreducibleSpace

theorem exists_isPreirreducible_nhd {B : Type} [CommRing B] [IsNoetherianRing B] (q : PrimeSpectrum B) (S : Type) [CommRing S]
    [Algebra B S] [IsLocalization.AtPrime S q.asIdeal] [IsDomain S] :
    ∃ V : Set (PrimeSpectrum B), IsOpen V ∧ q ∈ V ∧ IsPreirreducible V := by
  classical
  let I := RingHom.ker (algebraMap B S)
  have hI : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg B).1 inferInstance I
  have h : ∀ a : s, ∃ m : q.asIdeal.primeCompl, (m : B) * a = 0 := fun a =>
    (IsLocalization.map_eq_zero_iff q.asIdeal.primeCompl S _).1 (show (a : B) ∈ I from hs ▸ Ideal.subset_span a.2)
  choose m hm using h
  refine ⟨PrimeSpectrum.basicOpen ((∏ a, m a : q.asIdeal.primeCompl) : B), (PrimeSpectrum.basicOpen _).isOpen, (∏ a, m a).2, ?_⟩
  refine IsPreirreducible.open_subset (t := PrimeSpectrum.zeroLocus (I : Set B))
    ((PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical I hI.isRadical).2 hI).2 (PrimeSpectrum.basicOpen _).isOpen ?_
  intro r hr
  rw [← hs, PrimeSpectrum.zeroLocus_span]
  intro a ha
  have h0 : (m ⟨a, ha⟩ : B) * a ∈ r.asIdeal := by rw [hm ⟨a, ha⟩]; exact r.asIdeal.zero_mem
  refine (r.isPrime.mem_or_mem h0).resolve_left fun h1 => hr ?_
  refine Ideal.mem_of_dvd _ ?_ h1
  rw [Submonoid.coe_finsetProd]
  exact Finset.dvd_prod_of_mem (fun a => (m a : B)) (Finset.mem_univ _)

theorem stalk_of_smooth [SmoothOfRelativeDimension 1 X.hom] (x : X.left) :
    IsDomain (X.left.presheaf.stalk x) ∧ IsPrincipalIdealRing (X.left.presheaf.stalk x) := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := X.hom) x
  obtain rfl : U = ⊤ := by
    refine top_le_iff.1 fun y _ => ?_
    have h : X.hom x ∈ U := e hx
    rwa [Subsingleton.elim (α := PrimeSpectrum K) y (X.hom x)]
  obtain ⟨g, -, hg⟩ := hf.exists_etale_mvPolynomial
  let e₁ : MvPolynomial (Fin 1) Γ(Spec (.of K), ⊤) ≃+* Polynomial K :=
    (MvPolynomial.mapEquiv (Fin 1) (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv).trans
      (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv
  have : IsDomain (MvPolynomial (Fin 1) Γ(Spec (.of K), ⊤)) := e₁.toMulEquiv.isDomain _
  have : IsPrincipalIdealRing (MvPolynomial (Fin 1) Γ(Spec (.of K), ⊤)) :=
    IsPrincipalIdealRing.of_surjective e₁.symm.toRingHom e₁.symm.surjective
  algebraize [g]
  obtain ⟨h1, h2⟩ := atPrime_of_etale (A := MvPolynomial (Fin 1) Γ(Spec (.of K), ⊤)) (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  let := X.left.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := hV.isLocalization_stalk ⟨x, hx⟩
  let e₂ := IsLocalization.algEquiv (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.left.presheaf.stalk x)
    (Localization.AtPrime (hV.primeIdealOf ⟨x, hx⟩).asIdeal)
  exact ⟨e₂.toMulEquiv.isDomain _, IsPrincipalIdealRing.of_surjective e₂.symm.toRingHom e₂.symm.surjective⟩

theorem isLocallyNoetherian_of_smooth [SmoothOfRelativeDimension 1 X.hom] : IsLocallyNoetherian X.left :=
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  LocallyOfFiniteType.isLocallyNoetherian X.hom

theorem isIntegral_of_smooth [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] : IsIntegral X.left := by
  have := isLocallyNoetherian_of_smooth (X := X)
  have hd : ∀ x, IsDomain (X.left.presheaf.stalk x) := fun x => (stalk_of_smooth x).1
  have : IsReduced X.left := isReduced_of_isReduced_stalk _
  have : PreirreducibleSpace X.left := preirreducibleSpace_of_local fun x => by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    replace hU : IsAffineOpen U := hU
    have : IsNoetherianRing Γ(X.left, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    let := X.left.presheaf.algebra_section_stalk ⟨x, hx⟩
    have := hU.isLocalization_stalk ⟨x, hx⟩
    obtain ⟨V, hV, hq, hi⟩ := exists_isPreirreducible_nhd (hU.primeIdealOf ⟨x, hx⟩) (X.left.presheaf.stalk x)
    exact ⟨hU.fromSpec '' V, hU.fromSpec.isOpenEmbedding.isOpenMap V hV, ⟨_, hq, hU.fromSpec_primeIdealOf ⟨x, hx⟩⟩,
      hi.image _ hU.fromSpec.continuous.continuousOn⟩
  have : IrreducibleSpace X.left := { toNonempty := inferInstance }
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem isDedekindDomain_of_smooth [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] {U : X.left.Opens}
    (hU : IsAffineOpen U) (h : (U : Set X.left).Nonempty) : IsDedekindDomain Γ(X.left, U) := by
  have := isLocallyNoetherian_of_smooth (X := X)
  have := isIntegral_of_smooth (X := X)
  have : Nonempty U := h.to_subtype
  have hn : IsNoetherianRing Γ(X.left, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.2 ⟨hn, fun P hP hP' => ?_⟩
  have hy : hU.fromSpec ⟨P, hP'⟩ ∈ U := (hU.isoSpec.inv _).2
  let := X.left.presheaf.algebra_section_stalk ⟨_, hy⟩
  have : IsLocalization P.primeCompl (X.left.presheaf.stalk (hU.fromSpec ⟨P, hP'⟩)) := hU.isLocalization_stalk' ⟨P, hP'⟩ hy
  have := (stalk_of_smooth (hU.fromSpec ⟨P, hP'⟩)).2
  let e := IsLocalization.algEquiv P.primeCompl (X.left.presheaf.stalk (hU.fromSpec ⟨P, hP'⟩)) (Localization.AtPrime P)
  have : IsPrincipalIdealRing (Localization.AtPrime P) := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  exact { not_a_field' := fun h0 =>
    IsLocalization.AtPrime.not_isField _ hP (Localization.AtPrime P) (IsLocalRing.isField_iff_maximalIdeal_eq.2 h0) }

theorem exists_generic [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F), Nonempty (Generic X F) := by
  have := isIntegral_of_smooth (X := X)
  let η : Spec (.of X.left.functionField) ⟶ X.left := X.left.fromSpecStalk (genericPoint X.left)
  obtain ⟨φ, hφ⟩ := exists_specMap_eq₃ (η ≫ X.hom)
  have hg : ∀ {U : X.left.Opens}, (U : Set X.left).Nonempty → genericPoint X.left ∈ U := fun {U} h =>
    ((genericPoint_spec X.left).mem_open_set_iff U.isOpen).2 (by simpa using h)
  have top_le : ∀ {U : X.left.Opens}, (U : Set X.left).Nonempty → ⊤ ≤ η ⁻¹ᵁ U := fun {U} h =>
    top_le_of_closedPoint η (by
      have := hg h
      rwa [← Scheme.fromSpecStalk_closedPoint (x := genericPoint X.left)] at this)
  let := φ.toAlgebra
  refine ⟨X.left.functionField, inferInstance, this, ⟨⟨η, hφ.symm, top_le, isDedekindDomain_of_smooth, fun {U} hU h => ?_⟩⟩⟩
  have : Nonempty U := h.to_subtype
  have e : ev η U (top_le h) = (X.left.germToFunctionField U).hom :=
    ev_unique hU _ (hU.fromSpecStalk_eq_fromSpecStalk (hg h))
  have h1 := functionField_isFractionRing_of_isAffineOpen X.left U hU
  change @IsFractionRing Γ(X.left, U) _ X.left.functionField _ (ev η U (top_le h)).toAlgebra
  rw [e]
  exact h1

theorem nonempty_geomPoint [LocallyOfFiniteType X.hom] [Nonempty X.left] : Nonempty (GeomPoint X) := by
  obtain ⟨x⟩ := ‹Nonempty X.left›
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : Nontrivial (Fn X U) := inferInstanceAs (Nontrivial Γ(X.left, U))
  have hft : LocallyOfFiniteType (sp (algebraMap K (Fn X U))) := by
    have : LocallyOfFiniteType (hU.fromSpec ≫ X.hom) := inferInstance
    rwa [fromSpec_over hU] at this
  have : Algebra.FiniteType K (Fn X U) :=
    RingHom.finiteType_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hft)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Fn X U)
  let := Ideal.Quotient.field m
  have : Module.Finite K (Fn X U ⧸ m) := finite_of_finite_type_of_isJacobsonRing _ _
  let ψ : Fn X U →ₐ[K] AlgebraicClosure K := (IsAlgClosed.lift (S := Fn X U ⧸ m)).comp (Ideal.Quotient.mkₐ K m)
  refine ⟨Over.homMk (sp (ψ : Fn X U →+* AlgebraicClosure K) ≫ hU.fromSpec) ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (sp (ψ : Fn X U →+* AlgebraicClosure K) ≫ ·) (fromSpec_over hU)).trans ?_)
  rw [sp_comp, ψ.comp_algebraMap]
  rfl

end SectionsAndComplements.SchemesToFields
