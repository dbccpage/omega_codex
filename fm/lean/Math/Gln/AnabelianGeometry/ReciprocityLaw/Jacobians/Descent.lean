import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open ProPGrothendieck.FW TensorProduct IntermediateField

namespace Descent

section baseChange
variable {K k F₀ F : Type} [Field K] [Field k] [Field F₀] [Field F] [Algebra K k] [Algebra K F₀]
  [Algebra K F] [Algebra k F] [Algebra F₀ F] [IsScalarTower K k F] [IsScalarTower K F₀ F]

theorem isPushout_of_relations [Algebra.IsAlgebraic K k] {ι : Type} (x : ι → F₀)
    (h₀ : adjoin K (Set.range x) = ⊤) (h : adjoin k (Set.range (algebraMap F₀ F ∘ x)) = ⊤)
    (G : Set (MvPolynomial ι k))
    (hG : Ideal.span G = RingHom.ker (MvPolynomial.aeval (R := k) (algebraMap F₀ F ∘ x)))
    (hK : G ⊆ Set.range (MvPolynomial.map (algebraMap K k))) : Algebra.IsPushout K k F₀ F := by
  let μ : k ⊗[K] F₀ →ₐ[k] F := Algebra.TensorProduct.lift (Algebra.ofId k F)
    (IsScalarTower.toAlgHom K F₀ F) fun _ _ => .all _ _
  let i : F₀ →ₐ[K] k ⊗[K] F₀ := Algebra.TensorProduct.includeRight
  let φ : MvPolynomial ι k →ₐ[k] k ⊗[K] F₀ := MvPolynomial.aeval fun j => i (x j)
  have hμi (y) : μ (i y) = algebraMap F₀ F y := by simp [μ, i]
  have hμφ (p) : μ (φ p) = MvPolynomial.aeval (algebraMap F₀ F ∘ x) p := by
    simp only [φ, MvPolynomial.comp_aeval_apply, hμi, Function.comp_def]
  have hφ (p : MvPolynomial ι K) : φ (p.map (algebraMap K k)) = i (MvPolynomial.aeval x p) := by
    simp only [φ, MvPolynomial.aeval_map_algebraMap, MvPolynomial.comp_aeval_apply]
  have hker : Ideal.span G ≤ RingHom.ker φ := Ideal.span_le.2 fun p hp => by
    have h1 := RingHom.mem_ker.1 (hG.le (Ideal.subset_span hp))
    obtain ⟨q, rfl⟩ := hK hp
    rw [← hμφ, hφ, hμi, map_eq_zero] at h1
    rw [SetLike.mem_coe, RingHom.mem_ker, hφ, h1, map_zero]
  have hfrac (z : k ⊗[K] F₀) : ∃ p q, IsUnit (φ q) ∧ z * φ q = φ p := by
    induction z with
    | tmul c y =>
      obtain ⟨p, q, rfl⟩ := (mem_adjoin_range_iff K x y).1 (h₀ ▸ mem_top)
      by_cases hq : MvPolynomial.aeval x q = 0
      · exact ⟨0, 1, by simp, by simp [hq]⟩
      refine ⟨c • p.map (algebraMap K k), q.map (algebraMap K k), ?_, ?_⟩
      · rw [hφ]
        exact (Ne.isUnit hq).map i
      · rw [map_smul, hφ, hφ]
        simp [i, hq, smul_tmul']
    | add z w hz hw =>
      obtain ⟨p, q, hq, hz⟩ := hz
      obtain ⟨p', q', hq', hw⟩ := hw
      refine ⟨p * q' + p' * q, q * q', by rw [map_mul]; exact hq.mul hq', ?_⟩
      rw [map_add, map_mul, map_mul, map_mul, ← hz, ← hw]
      ring
  have hinj : Function.Injective μ := (injective_iff_map_eq_zero μ).2 fun z hz => by
    obtain ⟨p, q, hq, e⟩ := hfrac z
    rw [← hq.mul_left_eq_zero, e]
    exact hker (hG.ge (by rw [RingHom.mem_ker, ← hμφ, ← e, map_mul, hz, zero_mul]))
  have : IsDomain (k ⊗[K] F₀) := hinj.isDomain μ
  have hfield := Algebra.TensorProduct.isField_of_isAlgebraic K k F₀ (.inl inferInstance)
  have hsurj : Function.Surjective μ := fun y => by
    let E := μ.range.toIntermediateField'
      ((AlgEquiv.ofInjective μ hinj).symm.toMulEquiv.isField hfield)
    have : adjoin k (Set.range (algebraMap F₀ F ∘ x)) ≤ E :=
      adjoin_le_iff.2 (Set.range_subset_iff.2 fun j => ⟨_, hμi _⟩)
    exact this (h ▸ mem_top)
  exact ⟨.of_equiv (AlgEquiv.ofBijective μ ⟨hinj, hsurj⟩).toLinearEquiv hμi⟩

variable (F₀ F) in
theorem exists_extension [Algebra.IsPushout K k F₀ F] (g : k ≃ₐ[K] k) : ∃ s : F ≃ₐ[K] F,
    (∀ c, s (algebraMap k F c) = algebraMap k F (g c)) ∧
      ∀ z, s (algebraMap F₀ F z) = algebraMap F₀ F z := by
  let e := (Algebra.IsPushout.equiv K k F₀ F).restrictScalars K
  let s := e.symm.trans ((Algebra.TensorProduct.congr g (.refl : F₀ ≃ₐ[K] F₀)).trans e)
  have he (c z) : e (c ⊗ₜ z) = algebraMap k F c * algebraMap F₀ F z :=
    Algebra.IsPushout.equiv_tmul K k F₀ F c z
  have hs (c z) : s (e (c ⊗ₜ z)) = e (g c ⊗ₜ z) := by simp [s]
  exact ⟨s, fun c => by simpa [he] using hs c 1, fun z => by simpa [he] using hs 1 z⟩

variable (K k F₀ F) in
theorem trdeg_eq [Algebra.IsAlgebraic K k] [Algebra.IsPushout K k F₀ F] :
    Algebra.trdeg K F₀ = Algebra.trdeg k F := by
  have : Algebra.IsPushout K F₀ k F := .symm ‹_›
  have : Algebra.IsIntegral F₀ F := Algebra.IsPushout.isIntegral' K F₀ k F
  have h := (trdeg_add_eq K F₀ (A := F)).trans (trdeg_add_eq K k (A := F)).symm
  rwa [trdeg_eq_zero (R := F₀) (A := F), trdeg_eq_zero (R := K) (A := k), add_zero, zero_add] at h

end baseChange

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_constants {J : Set F} {x : F} (hx : x ∈ adjoin k J) : ∃ S : Finset k,
    ∀ E : Subfield F, J ⊆ E → (∀ c ∈ S, algebraMap k F c ∈ E) → x ∈ E := by
  classical
  induction hx using adjoin_induction with
  | mem x hx => exact ⟨∅, fun E hJ _ => hJ hx⟩
  | algebraMap c => exact ⟨{c}, fun E _ h => h c (by simp)⟩
  | inv x _ hx => exact hx.imp fun S hS E hJ h => inv_mem (hS E hJ h)
  | add x y _ _ hx hy =>
    obtain ⟨⟨S, hS⟩, T, hT⟩ := And.intro hx hy
    exact ⟨S ∪ T, fun E hJ h => add_mem (hS E hJ (Finset.forall_mem_union.1 h).1)
      (hT E hJ (Finset.forall_mem_union.1 h).2)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨S, hS⟩, T, hT⟩ := And.intro hx hy
    exact ⟨S ∪ T, fun E hJ h => mul_mem (hS E hJ (Finset.forall_mem_union.1 h).1)
      (hT E hJ (Finset.forall_mem_union.1 h).2)⟩

open scoped algebraAdjoinAdjoin in
theorem exists_affineModel [CharZero k] (h : Fn k F) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra B F), IsScalarTower k B F ∧
      IsDedekindDomain B ∧ IsFractionRing B F ∧ Algebra.FiniteType k B ∧
      ∃ t : B, Transcendental k (algebraMap B F t) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k F
  obtain ⟨t, rfl⟩ := Cardinal.mk_set_eq_one_iff.1 (hs.cardinalMk_eq_trdeg.trans h.2)
  have halg := hs.isAlgebraic_field
  rw [Subtype.range_coe] at halg
  have ht : Transcendental k t := hs.1.transcendental ⟨t, rfl⟩
  have : Algebra.EssFiniteType k F := fg_top_iff.1 h.1
  have : Algebra.EssFiniteType k⟮t⟯ F := .of_comp k _ _
  have : Module.Finite k⟮t⟯ F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let A := Algebra.adjoin k {t}
  let e := Polynomial.algEquivOfTranscendental k t ht
  have : IsPrincipalIdealRing A := .of_surjective e e.surjective
  have : Module.Finite A (integralClosure A F) := IsIntegralClosure.finite A k⟮t⟯ F _
  exact ⟨integralClosure A F, inferInstance, inferInstance, inferInstance, inferInstance,
    integralClosure.isDedekindDomain A k⟮t⟯ F,
    integralClosure.isFractionRing_of_finite_extension k⟮t⟯ F,
    .trans (S := A) (.equiv inferInstance e) inferInstance,
    algebraMap A _ ⟨t, Algebra.subset_adjoin rfl⟩, ht⟩

theorem exists_stable_place [CharZero k] [IsAlgClosed k] (h : Fn k F) :
    ∃ (V : Pl k F) (T : Finset F), ∀ x ∈ V.1, ∃ c : k, V.1.valuation (x - algebraMap k F c) < 1 ∧
      ∀ (g : k →+* k) (s : F →+* F), (∀ c, s (algebraMap k F c) = algebraMap k F (g c)) →
        (∀ t ∈ T, s t = t) → s x = x → g c = c := by
  classical
  obtain ⟨B, _, _, _, _, _, _, hB, t, ht⟩ := exists_affineModel h
  obtain ⟨r⟩ : Nonempty (B →ₐ[k] k) := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal B
    let := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
    exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k m)⟩
  obtain ⟨T, hT⟩ := hB.out
  have hc := IsScalarTower.algebraMap_apply k B F
  let p : IsDedekindDomain.HeightOneSpectrum B := ⟨RingHom.ker r, RingHom.ker_isPrime r, fun h => by
    have : t = algebraMap k B (r t) := (RingHom.injective_iff_ker_eq_bot r).2 h (by simp)
    exact ht (by rw [this, ← hc]; exact isAlgebraic_algebraMap _)⟩
  have hv (b : B) : p.valuation F (algebraMap B F b) < 1 ↔ r b = 0 := p.valuation_lt_one_iff_mem b
  refine ⟨⟨(p.valuation F).valuationSubring, fun c => hc c ▸ p.valuation_le_one _, ?_⟩,
    T.image (algebraMap B F) ∪ T.image fun b => algebraMap k F (r b), fun x hx => ?_⟩
  · rw [Ne, Valuation.valuationSubring_eq_top_iff, not_not]
    infer_instance
  obtain ⟨a, ⟨b, hb : r b ≠ 0⟩, hab : x * algebraMap B F b = _⟩ :=
    p.exists_primeCompl_mul_eq_of_integer x hx
  refine ⟨r a / r b, (p.valuation F).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.1 ?_,
    fun g s hs hsT hsx => ?_⟩
  · have h1 : p.valuation F (algebraMap B F b) = 1 :=
      (p.valuation_le_one b).antisymm (not_lt.1 (mt (hv b).1 hb))
    have := (hv (a - algebraMap k B (r a / r b) * b)).2 (by simp [hb])
    rwa [map_sub, map_mul, ← hc, ← hab, ← sub_mul, map_mul, h1, mul_one] at this
  simp only [Finset.forall_mem_union, Finset.forall_mem_image] at hsT
  have key (a : B) : ∃ a', s (algebraMap B F a) = algebraMap B F a' ∧ g (r a) = r a' := by
    have ha : a ∈ Algebra.adjoin k (T : Set B) := hT ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact ⟨a, hsT.1 ha, (algebraMap k F).injective ((hs _).symm.trans (hsT.2 ha))⟩
    | algebraMap c => exact ⟨algebraMap k B (g c), by rw [← hc, ← hc, hs], by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨a', ha⟩, b', hb⟩ := And.intro ha hb
      exact ⟨a' + b', by simp [ha, hb]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨⟨a', ha⟩, b', hb⟩ := And.intro ha hb
      exact ⟨a' * b', by simp [ha, hb]⟩
  obtain ⟨a', ha', hga⟩ := key a
  obtain ⟨b', hb', hgb⟩ := key b
  have : a' * b = a * b' := IsFractionRing.injective B F (by
    rw [map_mul, map_mul, ← ha', ← hb', ← hab, map_mul, hsx, mul_right_comm])
  rw [map_div₀, div_eq_div_iff ((map_ne_zero g).2 hb) hb, hga, hgb, ← map_mul, this, map_mul]

end Descent

theorem descent : Descent := by
  classical
  intro k F _ _ _ _ _ J hJ hdeg
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨V, T, hV⟩ := Descent.exists_stable_place (k := k) (F := F) ⟨⟨J, hJ⟩, hdeg⟩
  obtain ⟨u, hu⟩ : ∃ u, u ∉ V.1 := not_forall.1 fun h => V.2.2 (top_unique fun x _ => h x)
  obtain ⟨G, hG⟩ :=
    IsNoetherian.noetherian (RingHom.ker (MvPolynomial.aeval (R := k) ((↑) : J → F)))
  choose C hC using fun x : F => Descent.exists_constants (hJ.ge (mem_top (x := x)))
  refine ⟨G.biUnion MvPolynomial.coeffs ∪ (insert u T).biUnion C, fun K _ _ _ _ F₀ hS hF₀ => ?_⟩
  have : CharZero K := (algebraMap K k).charZero
  have : Algebra.IsAlgebraic K k := .tower_top (K := ℚ) K
  have : IsAlgClosure K k := ⟨‹_›, ‹_›⟩
  have hc := IsScalarTower.algebraMap_apply K k F
  have hJ₀ : (J : Set F) ⊆ F₀ := hF₀ ▸ subset_adjoin K _
  have hT (t) (ht : t ∈ insert u T) : t ∈ F₀ := hC t F₀.toSubfield hJ₀ fun c h => by
    obtain ⟨c, rfl⟩ := hS (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, ht, h⟩))
    exact hc c ▸ F₀.algebraMap_mem c
  let x (j : J) : F₀ := ⟨j, hJ₀ j.2⟩
  have hx : Set.range (algebraMap F₀ F ∘ x) = J := Subtype.range_coe
  have hgen : adjoin K (Set.range x) = ⊤ := lift_injective F₀ (by
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    exact (congrArg (adjoin K) hx).trans hF₀.symm)
  have hP : Algebra.IsPushout K k F₀ F :=
    Descent.isPushout_of_relations x hgen (by rw [hx, hJ]) G hG fun p hp =>
      MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun c h =>
        hS (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, h⟩))
  have hext (g : k ≃ₐ[K] k) : ∃ s : F ≃ₐ[K] F,
      (∀ c, s (algebraMap k F c) = algebraMap k F (g c)) ∧ ∀ z ∈ F₀, s z = z :=
    (Descent.exists_extension F₀ F g).imp fun s hs => ⟨hs.1, fun z hz => hs.2 ⟨z, hz⟩⟩
  refine ⟨hP, ⟨hgen ▸ fg_adjoin_of_finite (Set.finite_range x),
    (Descent.trdeg_eq K k F₀ F).trans hdeg⟩,
    ⟨⟨V.1.comap (algebraMap F₀ F), fun c => ?_, fun h => ?_⟩, fun y hy => ?_⟩, hext⟩
  · exact show algebraMap K F c ∈ V.1 from hc c ▸ V.2.1 _
  · exact hu (h.ge (ValuationSubring.mem_top (⟨u, hT u (by simp)⟩ : F₀)))
  obtain ⟨c, hyc, hfix⟩ := hV y hy
  obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) c).2 fun g => by
    obtain ⟨s, hs, hs₀⟩ := hext g
    exact hfix g s hs (fun t ht => hs₀ t (hT t (by simp [ht]))) (hs₀ y y.2)
  refine ⟨c, ?_⟩
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hyc ⊢
  rw [← hc] at hyc
  exact hyc.imp (fun h => Subtype.ext h) id

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
