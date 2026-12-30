import Mathlib
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionLowerBound
section
open MeasureTheory Set Metric Module Topology
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura
namespace UniformisationPurity

theorem int_empty {E' E : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : finrank ℝ E' < finrank ℝ E) (F : E' → E) (s : Set E') (hF : DifferentiableOn ℝ F s) :
    interior (F '' s) = ∅ := by
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨i, hi⟩ := (finrank_le_iff_exists_linearMap (R := ℝ) (M := E') (M' := E)).1 h.le
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have hp' : ∀ x, p (i x) = x := fun x => LinearMap.congr_fun hp x
  have h0 : μ (i '' s) = 0 := by
    refine measure_mono_null (t := (LinearMap.range i : Set E)) ?_ (Measure.addHaar_submodule μ _ ?_)
    · rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
    · intro ht
      have := LinearMap.finrank_range_le i
      rw [ht, finrank_top] at this
      omega
  have hd : DifferentiableOn ℝ (F ∘ p) (i '' s) := by
    refine hF.comp (LinearMap.toContinuousLinearMap p).differentiable.differentiableOn ?_
    rintro _ ⟨x, hx, rfl⟩
    rwa [hp']
  have h1 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hd h0
  have h2 : (F ∘ p) '' (i '' s) = F '' s := by
    rw [image_image]; simp only [Function.comp, hp']
  rw [h2] at h1
  exact (isOpen_interior.measure_eq_zero_iff μ).1 (measure_mono_null interior_subset h1)

theorem meagre_of {E : Type} [TopologicalSpace E] {K O : Set E} (hK : IsClosed K)
    (h : interior K ∩ O = ∅) : IsMeagre (K ∩ O) := by
  have : IsNowhereDense (frontier K) := by
    rw [isClosed_frontier.isNowhereDense_iff]; exact interior_frontier hK
  refine this.isMeagre.mono ?_
  rintro x ⟨hx, hxO⟩
  rw [hK.frontier_eq]
  exact ⟨hx, fun hi => (h ▸ (⟨hi, hxO⟩ : x ∈ interior K ∩ O) : x ∈ (∅ : Set E))⟩

theorem cov (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T]
    (W : (T →ₐ[ℂ] ℂ) → Set (T →ₐ[ℂ] ℂ))
    (hW : ∀ σ₀, ∃ (S : Finset T) (ε : ℝ), 0 < ε ∧ ∀ σ : T →ₐ[ℂ] ℂ,
      (∀ s ∈ S, ‖σ s - σ₀ s‖ < ε) → σ ∈ W σ₀) :
    ∃ C : Set (T →ₐ[ℂ] ℂ), C.Countable ∧ ⋃ x ∈ C, W x = univ := by
  obtain ⟨m, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType ℂ T›
  let e : (T →ₐ[ℂ] ℂ) → (Fin m → ℂ) := fun σ i => σ (q (MvPolynomial.X i))
  letI : TopologicalSpace (T →ₐ[ℂ] ℂ) := TopologicalSpace.induced e inferInstance
  have he : IsInducing e := ⟨rfl⟩
  haveI := he.secondCountableTopology
  have hc : ∀ s : T, Continuous fun σ : T →ₐ[ℂ] ℂ => σ s := by
    intro s
    obtain ⟨a, rfl⟩ := hq s
    induction a using MvPolynomial.induction_on with
    | C c =>
      have : (fun σ : T →ₐ[ℂ] ℂ => σ (q (MvPolynomial.C c))) = fun _ => c := by
        ext σ
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]; rfl
      rw [this]; exact continuous_const
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | mul_X a i ha =>
      simp only [map_mul]
      exact ha.mul ((continuous_apply i).comp he.continuous)
  refine TopologicalSpace.countable_cover_nhds fun σ₀ => ?_
  obtain ⟨S, ε, hε, h⟩ := hW σ₀
  have : ∀ᶠ σ in 𝓝 σ₀, ∀ s ∈ S, ‖σ s - σ₀ s‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro s _
    have h1 : Continuous fun σ : T →ₐ[ℂ] ℂ => ‖σ s - σ₀ s‖ := ((hc s).sub continuous_const).norm
    exact h1.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  exact this.mono h

theorem rel_of_std (T : Type) [CommRing T] [Algebra ℂ T] [h : Algebra.IsStandardSmooth ℂ T] :
    ∃ n, Algebra.IsStandardSmoothOfRelativeDimension n ℂ T := by
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h.out
  exact ⟨_, P.isStandardSmoothOfRelativeDimension rfl⟩

theorem gen_smooth (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] :
    ∃ g : B, g ≠ 0 ∧ Algebra.IsStandardSmooth ℂ (Localization.Away g) := by
  haveI : Algebra.FinitePresentation ℂ B := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : Algebra.IsSmoothAt ℂ (⊥ : Ideal B) := by
    have hs : (⊥ : Ideal B).primeCompl = nonZeroDivisors B := Ideal.primeCompl_bot
    haveI : IsFractionRing B (Localization.AtPrime (⊥ : Ideal B)) := by
      unfold IsFractionRing; rw [← hs]; infer_instance
    letI : Field (Localization.AtPrime (⊥ : Ideal B)) := IsFractionRing.toField B
    exact Algebra.FormallySmooth.of_perfectField
  obtain ⟨g, hg, h⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth ℂ (⊥ : Ideal B)
  exact ⟨g, by simpa using hg, h⟩

theorem strat (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (M : Set (A →ₐ[ℂ] ℂ) → Prop) (h0 : M ∅) (hm : ∀ s t, s ⊆ t → M t → M s)
    (hu : ∀ s t, M s → M t → M (s ∪ t)) (I₀ : Ideal A)
    (H : ∀ (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
      [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (φ : A →ₐ[ℂ] T), (∀ a ∈ I₀, φ a = 0) →
      M (range fun σ : T →ₐ[ℂ] ℂ => σ.comp φ)) (I : Ideal A) :
    I₀ ≤ I → M {σ | ∀ a ∈ I, σ a = 0} := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  induction I using IsNoetherian.induction with
  | hgt I ih =>
  intro hI
  have step : ∀ a ∉ I, M {σ | (∀ b ∈ I, σ b = 0) ∧ σ a = 0} := fun a ha => by
    have h1 : I < I ⊔ Ideal.span {a} := by
      refine lt_of_le_of_ne le_sup_left fun h => ha ?_
      rw [h]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
    refine hm _ _ ?_ (ih _ h1 (hI.trans h1.le))
    rintro σ ⟨h2, h3⟩ b hb
    have : I ⊔ Ideal.span {a} ≤ RingHom.ker σ := sup_le h2 ((Ideal.span_singleton_le_iff_mem _).2 h3)
    exact this hb
  by_cases hp : Ideal.IsPrime I
  · obtain ⟨g, hg, hs⟩ := gen_smooth (A ⧸ I)
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
    obtain ⟨n, hn⟩ := rel_of_std (Localization.Away (Ideal.Quotient.mk I g))
    have h1 := H (Localization.Away (Ideal.Quotient.mk I g)) n
      ((IsScalarTower.toAlgHom ℂ (A ⧸ I) _).comp (Ideal.Quotient.mkₐ ℂ I)) (fun a ha => by
        have : Ideal.Quotient.mk I a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hI ha)
        simp [this])
    refine hm _ _ ?_ (hu _ _ h1 (step g fun h => hg (Ideal.Quotient.eq_zero_iff_mem.2 h)))
    intro σ hσ
    by_cases hσg : σ g = 0
    · exact Or.inr ⟨hσ, hσg⟩
    · left
      let τ : (A ⧸ I) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ I σ hσ
      have hτ : ∀ y : Submonoid.powers (Ideal.Quotient.mk I g), IsUnit (τ y) := by
        rintro ⟨_, k, rfl⟩
        simp only [map_pow]
        exact (IsUnit.mk0 _ hσg).pow k
      refine ⟨IsLocalization.liftAlgHom hτ, ?_⟩
      ext a
      simp [τ]
      rfl
  · by_cases ht : I = ⊤
    · refine hm _ _ ?_ h0
      intro σ hσ
      have := hσ 1 (ht ▸ Submodule.mem_top)
      simp at this
    · obtain ⟨a, ha, b, hb, hab⟩ := (Ideal.not_isPrime_iff.1 hp).resolve_left ht
      refine hm _ _ ?_ (hu _ _ (step a ha) (step b hb))
      intro σ hσ
      have := hσ _ hab
      rw [map_mul, mul_eq_zero] at this
      exact this.imp (fun h => ⟨hσ, h⟩) fun h => ⟨hσ, h⟩
end UniformisationPurity
end UnitarySimilitudeShimura
end
end
section
open CategoryTheory AlgebraicGeometry Set Topology UnitaryShimuraModels
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura
namespace UniformisationPurity
variable {X : SmallScheme₄}

def pt (x : Sp ℂ ⟶ X) : X := x (IsLocalRing.closedPoint ℂ)
theorem eq_closedPoint_complex (q : Sp ℂ) : q = IsLocalRing.closedPoint ℂ :=
  Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
theorem le_iff (x : Sp ℂ ⟶ X) (U : X.Opens) : ⊤ ≤ x ⁻¹ᵁ U ↔ pt x ∈ U :=
  ⟨fun h => h (mem_univ _), fun h q _ => by rw [eq_closedPoint_complex q]; exact h⟩
theorem pt_comp {Y : SmallScheme₄} (x : Sp ℂ ⟶ X) (a : X ⟶ Y) : pt (x ≫ a) = a (pt x) := rfl

theorem alg_of {A : Type} [CommRing A] [Algebra ℂ A] (y : Sp ℂ ⟶ Sp A)
    (h : y ≫ spm (algebraMap ℂ A) = 𝟙 _) : ∃ σ : A →ₐ[ℂ] ℂ, spm σ.toRingHom = y := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  rw [← Spec.map_comp, ← Spec.map_id] at h
  have h2 := Spec.map_injective h
  exact ⟨{ φ.hom with commutes' := fun c => congr($(h2).hom c) }, rfl⟩

theorem factor {f : X ⟶ Sp ℂ} {A : Type} [CommRing A] [Algebra ℂ A] (a : Sp A ⟶ X) [IsOpenImmersion a]
    (ha : a ≫ f = spm (algebraMap ℂ A)) (x : Sp ℂ ⟶ X) (hx : x ≫ f = 𝟙 _) (h : pt x ∈ range a) :
    ∃ σ : A →ₐ[ℂ] ℂ, spm σ.toRingHom ≫ a = x := by
  have H : range x ⊆ range a := by
    rintro _ ⟨q, rfl⟩; rw [eq_closedPoint_complex q]; exact h
  obtain ⟨σ, hσ⟩ := alg_of (IsOpenImmersion.lift a x H) (by
    rw [← ha, ← Category.assoc, IsOpenImmersion.lift_fac, hx])
  exact ⟨σ, by rw [hσ, IsOpenImmersion.lift_fac]⟩

theorem spm_algHom_comp_spm_algebraMap {A T : Type} [CommRing A] [Algebra ℂ A] [CommRing T] [Algebra ℂ T] (φ : A →ₐ[ℂ] T) :
    spm φ.toRingHom ≫ spm (algebraMap ℂ A) = spm (algebraMap ℂ T) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact φ.comp_algebraMap

theorem aff_ex (f : X ⟶ Sp ℂ) (p : X) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (a : Sp A ⟶ X),
    IsOpenImmersion a ∧ p ∈ range a ∧ a ≫ f = spm (algebraMap ℂ A) := by
  obtain ⟨R, a, ha, hp, -⟩ := X.exists_affine_mem_range_and_range_subset (x := p) (U := ⊤) trivial
  letI : Algebra ℂ R := (Spec.preimage (a ≫ f)).hom.toAlgebra
  exact ⟨R, _, this, a, ha, hp, (Spec.map_preimage _).symm⟩

theorem finiteType_of_isOpenImmersion {f : X ⟶ Sp ℂ} [LocallyOfFiniteType f] {A : Type} [CommRing A] [Algebra ℂ A]
    (a : Sp A ⟶ X) [IsOpenImmersion a] (ha : a ≫ f = spm (algebraMap ℂ A)) : Algebra.FiniteType ℂ A := by
  have : LocallyOfFiniteType (spm (algebraMap ℂ A)) := ha ▸ inferInstance
  exact RingHom.finiteType_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this)

theorem loc_ex (Q : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop) (f : X ⟶ Sp ℂ)
    (hQ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (a : Sp A ⟶ X) [IsOpenImmersion a],
      a ≫ f = spm (algebraMap ℂ A) → RingHom.Locally Q (algebraMap ℂ A)) (p : X) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (a : Sp A ⟶ X),
      IsOpenImmersion a ∧ p ∈ range a ∧ a ≫ f = spm (algebraMap ℂ A) ∧ Q (algebraMap ℂ A) := by
  obtain ⟨A, _, _, a, _, ⟨q, rfl⟩, ha⟩ := aff_ex f p
  obtain ⟨s, hs, h⟩ := hQ A a ha
  obtain ⟨t, ht, htq⟩ : ∃ t ∈ s, t ∉ q.asIdeal := by
    by_contra! H
    exact q.2.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 H))
  have hq : q ∈ range (PrimeSpectrum.comap (algebraMap A (Localization.Away t))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ t]; exact htq
  obtain ⟨q', rfl⟩ := hq
  refine ⟨Localization.Away t, _, inferInstance, spm (algebraMap A _) ≫ a, inferInstance,
    ⟨q', rfl⟩, ?_, ?_⟩
  · rw [Category.assoc, ha]
    exact spm_algHom_comp_spm_algebraMap (IsScalarTower.toAlgHom ℂ A _)
  · rw [IsScalarTower.algebraMap_eq ℂ A]; exact h t ht

theorem std_rel (f : X ⟶ Sp ℂ) (d : ℕ) [SmoothOfRelativeDimension d f] (p : X) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (a : Sp A ⟶ X),
      IsOpenImmersion a ∧ p ∈ range a ∧ a ≫ f = spm (algebraMap ℂ A) ∧
      Algebra.IsStandardSmoothOfRelativeDimension d ℂ A := by
  obtain ⟨A, _, _, a, h1, h2, h3, h4⟩ := loc_ex (RingHom.IsStandardSmoothOfRelativeDimension d) f
    (fun A _ _ a _ ha => by
      have : SmoothOfRelativeDimension (0 + d) (a ≫ f) := inferInstance
      rw [zero_add, ha] at this
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).1 this) p
  exact ⟨A, _, _, a, h1, h2, h3, (RingHom.isStandardSmoothOfRelativeDimension_algebraMap ..).1 h4⟩

theorem exists_standardSmooth_affine_nhds (f : X ⟶ Sp ℂ) [Smooth f] (p : X) :
    ∃ (d : ℕ) (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (a : Sp A ⟶ X),
      IsOpenImmersion a ∧ p ∈ range a ∧ a ≫ f = spm (algebraMap ℂ A) ∧
      Algebra.IsStandardSmoothOfRelativeDimension d ℂ A := by
  obtain ⟨A, _, _, a, h1, h2, h3, h4⟩ := loc_ex RingHom.IsStandardSmooth f
    (fun A _ _ a _ ha => by
      have : Smooth (a ≫ f) := inferInstance
      rw [ha] at this
      exact ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 this).locally_isStandardSmooth) p
  have := RingHom.isStandardSmooth_algebraMap.1 h4
  obtain ⟨d, hd⟩ := rel_of_std A
  exact ⟨d, A, _, _, a, h1, h2, h3, hd⟩

theorem pt_ex (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [Nontrivial A] :
    Nonempty (A →ₐ[ℂ] ℂ) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI := Ideal.Quotient.field m
  haveI : Module.Finite ℂ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing _ _
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ m)⟩

theorem start (f : X ⟶ Sp ℂ) [LocallyOfFiniteType f] [IsReduced X] [IsNoetherian X] (Z : Set X)
    (hZ : Z ∈ irreducibleComponents X) : ∃ (d : ℕ) (x : Sp ℂ ⟶ X), x ≫ f = 𝟙 _ ∧ IsSmoothOfDimAt f d x ∧
      (d : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
  haveI : LocallyOfFinitePresentation f := inferInstance
  obtain ⟨o, ho, hne, hoZ⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
  obtain ⟨p, hp1, hp2⟩ := f.dense_smoothLocus_of_perfectField.inter_open_nonempty o ho hne
  let U : X.Opens := ⟨o, ho⟩ ⊓ f.smoothLocus
  haveI : Smooth (U.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, ← top_le_iff]
    intro y _
    exact y.2.2
  obtain ⟨d, A, _, _, a, _, ⟨q, -⟩, ha, hd⟩ := exists_standardSmooth_affine_nhds (U.ι ≫ f) ⟨p, hp1, hp2⟩
  rw [← Category.assoc] at ha
  haveI := finiteType_of_isOpenImmersion (a ≫ U.ι) ha
  haveI : Nontrivial A := PrimeSpectrum.nontrivial q
  obtain ⟨σ⟩ := pt_ex A
  haveI hs : SmoothOfRelativeDimension d (spm (algebraMap ℂ A)) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).2
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap ..).2 hd))
  refine ⟨d, spm σ.toRingHom ≫ a ≫ U.ι, ?_, ⟨(a ≫ U.ι).opensRange, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ha, spm_algHom_comp_spm_algebraMap]; exact Spec.map_id _
  · rw [le_iff, pt_comp]; exact ⟨_, rfl⟩
  · rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc, ha, ← zero_add d]
    infer_instance
  · haveI : Nonempty (Sp A) := ⟨q⟩
    refine (SmoothOfRelativeDimension.le_topologicalKrullDim (spm (algebraMap ℂ A)) d).trans ?_
    have hm : ∀ y, (a ≫ U.ι) y ∈ Z := fun y => hoZ (a y).2.1
    exact ((a ≫ U.ι).isOpenEmbedding.isInducing.codRestrict hm).topologicalKrullDim_le
end UniformisationPurity
end UnitarySimilitudeShimura
end
end
section
open MvPolynomial Metric
noncomputable section
namespace UnitarySimilitudeShimura
namespace PeriodChartCalculus
variable {ι : Type} [Fintype ι]

theorem contDiff_mvPolynomial_eval (p : MvPolynomial ι ℂ) : ContDiff ℂ ⊤ (fun x : ι → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

theorem hasStrictFDerivAt_mvPolynomial_eval (p : MvPolynomial ι ℂ) (a : ι → ℂ) :
    HasStrictFDerivAt (fun x : ι → ℂ => eval x p)
      (∑ i, eval a (pderiv i p) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)) a := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    refine (hasStrictFDerivAt_const (𝕜 := ℂ) c a).congr_fderiv ?_
    ext v
    simp
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.add hq).congr_fderiv ?_
    ext v
    simp [Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    have h2 : HasStrictFDerivAt (fun x : ι → ℂ => x i) (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ) a :=
      (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).hasStrictFDerivAt
    have := hp.mul h2
    simp only [map_mul, eval_X]
    refine HasStrictFDerivAt.congr_fderiv this ?_
    classical
    ext v
    simp [Derivation.leibniz, pderiv_X, Finset.sum_add_distrib, add_mul, Finset.mul_sum, Pi.single_apply]
    have e : ∀ x, eval a (if i = x then p else 0) * v x = if i = x then eval a p * v x else 0 :=
      fun x => by split_ifs <;> simp
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc]

variable {T : Type} [CommRing T] [Algebra ℂ T] {σ' : Type} [Fintype σ']

theorem hom_eval (P : Algebra.Presentation ℂ T ι σ') (τ : T →ₐ[ℂ] ℂ) (q : P.Ring) :
    τ (algebraMap P.Ring T q) = eval (fun i => τ (P.val i)) q := by
  rw [P.algebraMap_eq]
  change (τ.comp (aeval P.val)) q = _
  rw [MvPolynomial.comp_aeval]
  rfl

theorem ker_le (P : Algebra.Presentation ℂ T ι σ') (p : ι → ℂ) (h : ∀ j, eval p (P.relation j) = 0) :
    ∀ a ∈ P.ker, (aeval p : P.Ring →ₐ[ℂ] ℂ) a = 0 := fun a ha => by
  rw [← P.span_range_relation_eq_ker] at ha
  have : Ideal.span (Set.range P.relation) ≤ RingHom.ker (aeval p : P.Ring →ₐ[ℂ] ℂ).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simpa [RingHom.mem_ker, aeval_eq_eval] using h j
  simpa [RingHom.mem_ker] using this ha

def toHom (P : Algebra.Presentation ℂ T ι σ') (p : ι → ℂ) (h : ∀ j, eval p (P.relation j) = 0) :
    T →ₐ[ℂ] ℂ :=
  (Ideal.Quotient.liftₐ P.ker (aeval p : P.Ring →ₐ[ℂ] ℂ) (ker_le P p h)).comp
    (P.quotientEquiv.restrictScalars ℂ).symm.toAlgHom

theorem toHom_apply (P : Algebra.Presentation ℂ T ι σ') (p : ι → ℂ)
    (h : ∀ j, eval p (P.relation j) = 0) (q : P.Ring) :
    toHom P p h (algebraMap P.Ring T q) = eval p q := by
  have : (P.quotientEquiv.restrictScalars ℂ).symm (algebraMap P.Ring T q) =
      Ideal.Quotient.mk P.ker q := by
    rw [AlgEquiv.symm_apply_eq]
    exact (P.quotientEquiv_mk q).symm
  change Ideal.Quotient.liftₐ P.ker (aeval p : P.Ring →ₐ[ℂ] ℂ) (ker_le P p h)
    ((P.quotientEquiv.restrictScalars ℂ).symm (algebraMap P.Ring T q)) = _
  rw [this]
  simp [aeval_eq_eval]

theorem hom_ext' (P : Algebra.Presentation ℂ T ι σ') {τ τ' : T →ₐ[ℂ] ℂ}
    (h : ∀ i, τ (P.val i) = τ' (P.val i)) : τ = τ' := by
  ext s
  obtain ⟨q, rfl⟩ := P.algebraMap_surjective s
  rw [hom_eval, hom_eval]
  simp only [h]

theorem val_eq (P : Algebra.Presentation ℂ T ι σ') (i : ι) : P.val i = algebraMap P.Ring T (X i) := by
  simp [P.algebraMap_eq]

theorem toHom_val (P : Algebra.Presentation ℂ T ι σ') (p : ι → ℂ)
    (h : ∀ j, eval p (P.relation j) = 0) (i : ι) : toHom P p h (P.val i) = p i := by
  rw [val_eq, toHom_apply, eval_X]

theorem rel_zero (P : Algebra.Presentation ℂ T ι σ') (τ : T →ₐ[ℂ] ℂ) (j : σ') :
    eval (fun i => τ (P.val i)) (P.relation j) = 0 := by
  rw [← hom_eval, P.algebraMap_eq]
  simp [P.aeval_val_relation]

theorem chart_of_pres (P : Algebra.SubmersivePresentation ℂ T ι σ') {n : ℕ}
    (hn : P.toPresentation.dimension = n) (σ₀ : T →ₐ[ℂ] ℂ) : Nonempty (UnitaryShimuraModels.Chart T n σ₀) := by
  classical
  set Q := P.toPresentation with hQ
  have hc1 : Fintype.card {i // i ∈ Set.range P.map} = Fintype.card σ' :=
    (Fintype.card_congr (Equiv.ofInjective _ P.map_inj)).symm
  have hle : Fintype.card σ' ≤ Fintype.card ι := Fintype.card_le_of_injective _ P.map_inj
  have hcard : Fintype.card {i // i ∉ Set.range P.map} = n := by
    rw [Fintype.card_subtype_compl, ← hn, Algebra.Presentation.dimension, hc1]
    simp [Nat.card_eq_fintype_card]
  let eqv : Fin n ≃ {i // i ∉ Set.range P.map} := (Fintype.equivFinOfCardEq hcard).symm
  let col : Fin n → ι := fun k => (eqv k).1
  let a : ι → ℂ := fun i => σ₀ (Q.val i)
  let Φ : (ι → ℂ) → (Fin n → ℂ) × (σ' → ℂ) :=
    fun x => (fun k => x (col k), fun j => eval x (Q.relation j))
  let D₁ : (ι → ℂ) →L[ℂ] (Fin n → ℂ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (col k)
  let D₂ : (ι → ℂ) →L[ℂ] (σ' → ℂ) := ContinuousLinearMap.pi fun j =>
    ∑ i, eval a (pderiv i (Q.relation j)) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)
  have hs : HasStrictFDerivAt Φ (D₁.prod D₂) a := by
    refine HasStrictFDerivAt.prodMk D₁.hasStrictFDerivAt ?_
    refine hasStrictFDerivAt_pi'.2 fun j => ?_
    exact hasStrictFDerivAt_mvPolynomial_eval _ _
  have hdet : ((Matrix.map P.jacobiMatrix (eval a))).det ≠ 0 := by
    have h1 : IsUnit (σ₀ P.jacobian) := P.jacobian_isUnit.map σ₀
    rw [P.jacobian_eq_jacobiMatrix_det] at h1
    have h2 := hom_eval Q σ₀ P.jacobiMatrix.det
    rw [show (Matrix.map P.jacobiMatrix (eval a)).det = eval a P.jacobiMatrix.det from
      ((eval a).map_det _).symm]
    change IsUnit (σ₀ (algebraMap Q.Ring T _)) at h1
    rw [h2] at h1
    exact h1.ne_zero
  have hinj : Function.Injective (D₁.prod D₂) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : ∀ k, v (col k) = 0 := fun k => congrFun (congrArg Prod.fst hv) k
    have h2 : ∀ j, ∑ i, eval a (pderiv i (Q.relation j)) * v i = 0 := fun j => by
      have := congrFun (congrArg Prod.snd hv) j
      simpa [D₂] using this
    have h3 : ∀ i, i ∉ Set.range P.map → v i = 0 := fun i hi => by
      have := h1 (eqv.symm ⟨i, hi⟩)
      simpa [col] using this
    have h4 : (fun j => v (P.map j)) = 0 := by
      refine Matrix.eq_zero_of_vecMul_eq_zero hdet ?_
      ext j
      refine Eq.trans ?_ (h2 j)
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, P.jacobiMatrix_apply]
      exact Fintype.sum_of_injective P.map P.map_inj _ _ (fun i hi => by simp [h3 i hi])
        (fun i => by rw [mul_comm])
    ext i
    by_cases hi : i ∈ Set.range P.map
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun h4 j
    · exact h3 i hi
  have hdim : Module.finrank ℂ (ι → ℂ) = Module.finrank ℂ ((Fin n → ℂ) × (σ' → ℂ)) := by
    have : Fintype.card ι = n + Fintype.card σ' := by
      have := Fintype.card_subtype_compl (fun i => i ∈ Set.range P.map)
      omega
    simp [this]
  let E : (ι → ℂ) ≃L[ℂ] ((Fin n → ℂ) × (σ' → ℂ)) :=
    (LinearMap.linearEquivOfInjective (D₁.prod D₂).toLinearMap hinj hdim).toContinuousLinearEquiv
  have hE : HasFDerivAt Φ (E : (ι → ℂ) →L[ℂ] ((Fin n → ℂ) × (σ' → ℂ))) a := by
    have : (E : (ι → ℂ) →L[ℂ] ((Fin n → ℂ) × (σ' → ℂ))) = D₁.prod D₂ := by
      ext v <;> rfl
    rw [this]
    exact hs.hasFDerivAt
  have hC : ContDiffAt ℂ 1 Φ a := by
    refine ContDiff.contDiffAt ?_
    refine ContDiff.prodMk ?_ ?_
    · exact contDiff_pi.2 fun k => contDiff_apply ℂ ℂ (col k)
    · exact contDiff_pi.2 fun j => (contDiff_mvPolynomial_eval (Q.relation j)).of_le le_top
  have h10 : (1 : WithTop ℕ∞) ≠ 0 := by simp
  let e := hC.toOpenPartialHomeomorph Φ hE h10
  have ha : a ∈ e.source := hC.mem_toOpenPartialHomeomorph_source hE h10
  have hb : Φ a ∈ e.target := hC.image_mem_toOpenPartialHomeomorph_target hE h10
  have hd : ContDiffAt ℂ 1 e.symm (Φ a) := hC.to_localInverse hE h10
  have hF0 : ∀ j, eval a (Q.relation j) = 0 := rel_zero Q σ₀
  let ins : (Fin n → ℂ) → (Fin n → ℂ) × (σ' → ℂ) := fun z => (fun k => a (col k) + z k, 0)
  have hins : Differentiable ℂ ins := by
    refine Differentiable.prodMk ?_ (differentiable_const _)
    exact differentiable_pi.2 fun k => (differentiable_const _).add (differentiable_apply k)
  have hins0 : ins 0 = Φ a := by
    ext1
    · simp [ins, Φ]
    · ext j; simp [ins, Φ, hF0 j]
  have hev : ∀ᶠ z in nhds (0 : Fin n → ℂ), ins z ∈ e.target ∧ ContDiffAt ℂ 1 e.symm (ins z) := by
    have h1 : ∀ᶠ y in nhds (Φ a), y ∈ e.target ∧ ContDiffAt ℂ 1 e.symm y :=
      (e.open_target.eventually_mem hb).and (hd.eventually (by simp))
    rw [← hins0] at h1
    exact hins.continuous.continuousAt.eventually h1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let p : (Fin n → ℂ) → ι → ℂ := fun z => e.symm (ins z)
  have hΦp : ∀ z ∈ ball (0 : Fin n → ℂ) r, Φ (p z) = ins z := fun z hz => e.right_inv (hball z hz).1
  have hrel : ∀ z ∈ ball (0 : Fin n → ℂ) r, ∀ j, eval (p z) (Q.relation j) = 0 := fun z hz j =>
    congrFun (congrArg Prod.snd (hΦp z hz)) j
  let σ : (Fin n → ℂ) → (T →ₐ[ℂ] ℂ) := fun z =>
    if h : z ∈ ball (0 : Fin n → ℂ) r then toHom Q (p z) (hrel z h) else σ₀
  have hσ : ∀ z (h : z ∈ ball (0 : Fin n → ℂ) r), σ z = toHom Q (p z) (hrel z h) := fun z h => dif_pos h
  have h0 : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) r := mem_ball_self hr
  have hp0 : p 0 = a := by
    change e.symm (ins 0) = a
    rw [hins0]
    exact e.left_inv ha
  refine ⟨⟨r, hr, σ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine hom_ext' Q fun i => ?_
    rw [hσ 0 h0, toHom_val, hp0]
  · intro s
    obtain ⟨q, rfl⟩ := Q.algebraMap_surjective s
    have : DifferentiableOn ℂ (fun z => eval (p z) q) (ball 0 r) := fun z hz => by
      have h1 : DifferentiableAt ℂ p z :=
        ((hball z hz).2.differentiableAt (by simp)).comp z (hins z)
      exact (((contDiff_mvPolynomial_eval q).differentiable (by simp)) (p z)).comp z h1 |>.differentiableWithinAt
    refine this.congr fun z hz => ?_
    rw [hσ z hz, toHom_apply]
  · intro z hz z' hz' h
    have h1 : p z = p z' := by
      ext i
      have := congrArg (fun τ : T →ₐ[ℂ] ℂ => τ (Q.val i)) h
      simpa only [hσ z hz, hσ z' hz', toHom_val] using this
    have h2 : ins z = ins z' := by rw [← hΦp z hz, ← hΦp z' hz', h1]
    ext k
    have := congrFun (congrArg Prod.fst h2) k
    simpa [ins] using this
  · refine ⟨fun k => Q.val (col k), fun z hz k => ?_⟩
    rw [hσ z hz, toHom_val]
    exact congrFun (congrArg Prod.fst (hΦp z hz)) k
  · intro r' hr'
    have hm : 0 < min r r' := lt_min hr hr'
    have hcont : Continuous (fun x : ι → ℂ => fun k => x (col k) - a (col k)) := by fun_prop
    have hev2 : ∀ᶠ x in nhds a, x ∈ e.source ∧
        (fun k => x (col k) - a (col k)) ∈ ball (0 : Fin n → ℂ) (min r r') := by
      refine (e.open_source.eventually_mem ha).and (hcont.continuousAt.eventually ?_)
      have h0' : (fun k => a (col k) - a (col k)) = (0 : Fin n → ℂ) := by ext k; simp
      change ∀ᶠ y in nhds (fun k => a (col k) - a (col k)), y ∈ ball (0 : Fin n → ℂ) (min r r')
      rw [h0']
      exact ball_mem_nhds _ hm
    obtain ⟨ε, hε, hx⟩ := Metric.eventually_nhds_iff.1 hev2
    refine ⟨Finset.univ.image Q.val, ε, hε, fun σ' hσ' => ?_⟩
    let x : ι → ℂ := fun i => σ' (Q.val i)
    have hxa : dist x a < ε := by
      rw [dist_pi_lt_iff hε]
      intro i
      rw [Complex.dist_eq]
      exact hσ' _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨hxs, hxb⟩ := hx hxa
    set z : Fin n → ℂ := fun k => x (col k) - a (col k) with hz
    have hzr : z ∈ ball (0 : Fin n → ℂ) r := ball_subset_ball (min_le_left _ _) hxb
    refine ⟨z, hxb, ?_⟩
    have hΦx : Φ x = ins z := by
      ext1
      · ext k; simp [ins, Φ, hz]
      · ext j; exact rel_zero Q σ' j
    have hpx : p z = x := by
      change e.symm (ins z) = x
      rw [← hΦx]
      exact e.left_inv hxs
    refine hom_ext' Q fun i => ?_
    rw [hσ z hzr, toHom_val, hpx]

end PeriodChartCalculus

theorem chart_ex (T : Type) [CommRing T] [Algebra ℂ T] (n : ℕ)
    [h : Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (σ₀ : T →ₐ[ℂ] ℂ) :
    Nonempty (UnitaryShimuraModels.Chart T n σ₀) := by
  obtain ⟨ι, σ', _, _, P, hP⟩ := h.out
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite σ'
  exact PeriodChartCalculus.chart_of_pres P hP σ₀
end UnitarySimilitudeShimura
end
end
section
open MvPolynomial Metric
noncomputable section
namespace UnitarySimilitudeShimura
namespace PeriodChartCalculus
variable {ι : Type} [Fintype ι] {T : Type} [CommRing T] [Algebra ℂ T] {σ' : Type} [Fintype σ']

def toHomR {A : Type} [CommRing A] [Algebra ℂ A] (P : Algebra.Presentation ℂ T ι σ') (p : ι → A)
    (h : ∀ j, aeval p (P.relation j) = 0) : T →ₐ[ℂ] A :=
  (Ideal.Quotient.liftₐ P.ker (aeval p : P.Ring →ₐ[ℂ] A) (fun a ha => by
    rw [← P.span_range_relation_eq_ker] at ha
    have : Ideal.span (Set.range P.relation) ≤ RingHom.ker (aeval p : P.Ring →ₐ[ℂ] A).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simpa [RingHom.mem_ker] using h j
    simpa [RingHom.mem_ker] using this ha)).comp
    (P.quotientEquiv.restrictScalars ℂ).symm.toAlgHom

theorem toHomR_apply {A : Type} [CommRing A] [Algebra ℂ A] (P : Algebra.Presentation ℂ T ι σ') (p : ι → A)
    (h : ∀ j, aeval p (P.relation j) = 0) (q : P.Ring) :
    toHomR P p h (algebraMap P.Ring T q) = aeval p q := by
  have : (P.quotientEquiv.restrictScalars ℂ).symm (algebraMap P.Ring T q) =
      Ideal.Quotient.mk P.ker q := by
    rw [AlgEquiv.symm_apply_eq]
    exact (P.quotientEquiv_mk q).symm
  simp only [toHomR, AlgHom.comp_apply]
  erw [this]
  simp
  exact Ideal.Quotient.lift_mk _ _ _

theorem taylor (a v : ι → ℂ) (q : MvPolynomial ι ℂ) :
    aeval (fun i => (TrivSqZeroExt.inl (a i) + TrivSqZeroExt.inr (v i) : DualNumber ℂ)) q =
      TrivSqZeroExt.inl (eval a q) + TrivSqZeroExt.inr (∑ i, eval a (pderiv i q) * v i) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    ext <;> simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
    abel
  | mul_X p i hp =>
    classical
    simp only [map_mul, aeval_X, hp, eval_X, Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply]
    ext
    · simp
    · simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm, apply_ite]
      have e : ∑ x, v x * ((if i = x then eval a p else 0) + a i * eval a (pderiv x p)) =
          v i * eval a p + ∑ x, a i * (v x * eval a (pderiv x p)) := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e, add_comm]

theorem snd_hom (P : Algebra.Presentation ℂ T ι σ') (σ₀ : T →ₐ[ℂ] ℂ) (τ : T →ₐ[ℂ] DualNumber ℂ)
    (hf : ∀ b, (τ b).fst = σ₀ b) (q : P.Ring) :
    (τ (algebraMap P.Ring T q)).snd =
      ∑ i, eval (fun i => σ₀ (P.val i)) (pderiv i q) * (τ (P.val i)).snd := by
  have h1 : τ (algebraMap P.Ring T q) = aeval (fun i => τ (P.val i)) q := by
    rw [P.algebraMap_eq]
    change (τ.comp (aeval P.val)) q = _
    rw [MvPolynomial.comp_aeval]
  have h2 : (fun i => τ (P.val i)) = fun i => (TrivSqZeroExt.inl (σ₀ (P.val i)) +
      TrivSqZeroExt.inr (τ (P.val i)).snd : DualNumber ℂ) := by
    ext i
    · simp [hf]
    · simp
  rw [h1, h2, taylor]
  simp
end PeriodChartCalculus
end UnitarySimilitudeShimura
end
end
section
open MvPolynomial Metric
noncomputable section
namespace UnitarySimilitudeShimura
namespace PeriodChartCalculus
variable {ι : Type} [Fintype ι] {T : Type} [CommRing T] [Algebra ℂ T] {σ' : Type} [Fintype σ']

def SeparatesTangentVectors (σ₀ : T →ₐ[ℂ] ℂ) {m : ℕ} (u : Fin m → T) : Prop :=
  ∀ τ : T →ₐ[ℂ] DualNumber ℂ, (∀ b, (τ b).fst = σ₀ b) → (∀ k, (τ (u k)).snd = 0) → ∀ b, (τ b).snd = 0

theorem chart_tan (P : Algebra.SubmersivePresentation ℂ T ι σ') {m : ℕ}
    (hn : P.toPresentation.dimension = m) (σ₀ : T →ₐ[ℂ] ℂ) (u : Fin m → T) (ht : SeparatesTangentVectors σ₀ u) :
    ∃ c : UnitaryShimuraModels.Chart T m σ₀, ∀ z ∈ ball (0 : Fin m → ℂ) c.r, ∀ i, c.σ z (u i) = σ₀ (u i) + z i := by
  classical
  set Q := P.toPresentation with hQ
  have hle : Fintype.card σ' ≤ Fintype.card ι := Fintype.card_le_of_injective _ P.map_inj
  have hcard : Fintype.card ι = m + Fintype.card σ' := by
    have : Fintype.card ι - Fintype.card σ' = m := by
      rw [← hn, Algebra.Presentation.dimension]; simp [Nat.card_eq_fintype_card]
    omega
  obtain ⟨q, hq⟩ : ∃ q : Fin m → Q.Ring, ∀ k, algebraMap Q.Ring T (q k) = u k :=
    ⟨fun k => (Q.algebraMap_surjective (u k)).choose,
      fun k => (Q.algebraMap_surjective (u k)).choose_spec⟩
  let a : ι → ℂ := fun i => σ₀ (Q.val i)
  have hσa : ∀ p : Q.Ring, σ₀ (algebraMap Q.Ring T p) = eval a p := hom_eval Q σ₀
  let Φ : (ι → ℂ) → (Fin m → ℂ) × (σ' → ℂ) :=
    fun x => (fun k => eval x (q k), fun j => eval x (Q.relation j))
  let D₁ : (ι → ℂ) →L[ℂ] (Fin m → ℂ) := ContinuousLinearMap.pi fun k =>
    ∑ i, eval a (pderiv i (q k)) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)
  let D₂ : (ι → ℂ) →L[ℂ] (σ' → ℂ) := ContinuousLinearMap.pi fun j =>
    ∑ i, eval a (pderiv i (Q.relation j)) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)
  have hs : HasStrictFDerivAt Φ (D₁.prod D₂) a := by
    refine HasStrictFDerivAt.prodMk ?_ ?_
    · exact hasStrictFDerivAt_pi'.2 fun j => hasStrictFDerivAt_mvPolynomial_eval _ _
    · exact hasStrictFDerivAt_pi'.2 fun j => hasStrictFDerivAt_mvPolynomial_eval _ _
  have hF0 : ∀ j, eval a (Q.relation j) = 0 := rel_zero Q σ₀
  have hinj : Function.Injective (D₁.prod D₂) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : ∀ k, ∑ i, eval a (pderiv i (q k)) * v i = 0 := fun k => by
      have := congrFun (congrArg Prod.fst hv) k
      simpa [D₁] using this
    have h2 : ∀ j, ∑ i, eval a (pderiv i (Q.relation j)) * v i = 0 := fun j => by
      have := congrFun (congrArg Prod.snd hv) j
      simpa [D₂] using this
    let pv : ι → DualNumber ℂ := fun i => TrivSqZeroExt.inl (a i) + TrivSqZeroExt.inr (v i)
    have hrel : ∀ j, aeval pv (Q.relation j) = 0 := fun j => by
      rw [taylor, hF0 j, h2 j]; simp
    let τ := toHomR Q pv hrel
    have hτ : ∀ p : Q.Ring, τ (algebraMap Q.Ring T p) = TrivSqZeroExt.inl (eval a p) +
        TrivSqZeroExt.inr (∑ i, eval a (pderiv i p) * v i) := fun p => by
      rw [toHomR_apply, taylor]
    have hfst : ∀ b, (τ b).fst = σ₀ b := fun b => by
      obtain ⟨p, rfl⟩ := Q.algebraMap_surjective b
      rw [hτ, hσa]; simp
    have hu : ∀ k, (τ (u k)).snd = 0 := fun k => by
      rw [← hq k, hτ, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, h1 k, zero_add]
    ext i
    have := ht τ hfst hu (Q.val i)
    rw [val_eq, hτ] at this
    simpa [pderiv_X, Pi.single_apply, Finset.sum_ite_eq] using this
  have hdim : Module.finrank ℂ (ι → ℂ) = Module.finrank ℂ ((Fin m → ℂ) × (σ' → ℂ)) := by
    simp [hcard]
  let E : (ι → ℂ) ≃L[ℂ] ((Fin m → ℂ) × (σ' → ℂ)) :=
    (LinearMap.linearEquivOfInjective (D₁.prod D₂).toLinearMap hinj hdim).toContinuousLinearEquiv
  have hE : HasFDerivAt Φ (E : (ι → ℂ) →L[ℂ] ((Fin m → ℂ) × (σ' → ℂ))) a := by
    have : (E : (ι → ℂ) →L[ℂ] ((Fin m → ℂ) × (σ' → ℂ))) = D₁.prod D₂ := by
      ext v <;> rfl
    rw [this]
    exact hs.hasFDerivAt
  have hC : ContDiffAt ℂ 1 Φ a := by
    refine ContDiff.contDiffAt ?_
    refine ContDiff.prodMk ?_ ?_
    · exact contDiff_pi.2 fun k => (contDiff_mvPolynomial_eval (q k)).of_le le_top
    · exact contDiff_pi.2 fun j => (contDiff_mvPolynomial_eval (Q.relation j)).of_le le_top
  have h10 : (1 : WithTop ℕ∞) ≠ 0 := by simp
  let e := hC.toOpenPartialHomeomorph Φ hE h10
  have ha : a ∈ e.source := hC.mem_toOpenPartialHomeomorph_source hE h10
  have hb : Φ a ∈ e.target := hC.image_mem_toOpenPartialHomeomorph_target hE h10
  have hd : ContDiffAt ℂ 1 e.symm (Φ a) := hC.to_localInverse hE h10
  let ins : (Fin m → ℂ) → (Fin m → ℂ) × (σ' → ℂ) := fun z => (fun k => eval a (q k) + z k, 0)
  have hins : Differentiable ℂ ins := by
    refine Differentiable.prodMk ?_ (differentiable_const _)
    exact differentiable_pi.2 fun k => (differentiable_const _).add (differentiable_apply k)
  have hins0 : ins 0 = Φ a := by
    ext1
    · simp [ins, Φ]
    · ext j; simp [ins, Φ, hF0 j]
  have hev : ∀ᶠ z in nhds (0 : Fin m → ℂ), ins z ∈ e.target ∧ ContDiffAt ℂ 1 e.symm (ins z) := by
    have h1 : ∀ᶠ y in nhds (Φ a), y ∈ e.target ∧ ContDiffAt ℂ 1 e.symm y :=
      (e.open_target.eventually_mem hb).and (hd.eventually (by simp))
    rw [← hins0] at h1
    exact hins.continuous.continuousAt.eventually h1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let p : (Fin m → ℂ) → ι → ℂ := fun z => e.symm (ins z)
  have hΦp : ∀ z ∈ ball (0 : Fin m → ℂ) r, Φ (p z) = ins z := fun z hz => e.right_inv (hball z hz).1
  have hrel : ∀ z ∈ ball (0 : Fin m → ℂ) r, ∀ j, eval (p z) (Q.relation j) = 0 := fun z hz j =>
    congrFun (congrArg Prod.snd (hΦp z hz)) j
  let σ : (Fin m → ℂ) → (T →ₐ[ℂ] ℂ) := fun z =>
    if h : z ∈ ball (0 : Fin m → ℂ) r then toHom Q (p z) (hrel z h) else σ₀
  have hσ : ∀ z (h : z ∈ ball (0 : Fin m → ℂ) r), σ z = toHom Q (p z) (hrel z h) := fun z h => dif_pos h
  have h0 : (0 : Fin m → ℂ) ∈ ball (0 : Fin m → ℂ) r := mem_ball_self hr
  have hp0 : p 0 = a := by
    change e.symm (ins 0) = a
    rw [hins0]
    exact e.left_inv ha
  have hcrd : ∀ z ∈ ball (0 : Fin m → ℂ) r, ∀ k, σ z (u k) = σ₀ (u k) + z k := fun z hz k => by
    rw [← hq k, hσ z hz, toHom_apply, hσa]
    exact congrFun (congrArg Prod.fst (hΦp z hz)) k
  refine ⟨⟨r, hr, σ, ?_, ?_, ?_, ⟨u, hcrd⟩, ?_⟩, hcrd⟩
  · refine hom_ext' Q fun i => ?_
    rw [hσ 0 h0, toHom_val, hp0]
  · intro s
    obtain ⟨pq, rfl⟩ := Q.algebraMap_surjective s
    have : DifferentiableOn ℂ (fun z => eval (p z) pq) (ball 0 r) := fun z hz => by
      have h1 : DifferentiableAt ℂ p z :=
        ((hball z hz).2.differentiableAt (by simp)).comp z (hins z)
      exact (((contDiff_mvPolynomial_eval pq).differentiable (by simp)) (p z)).comp z h1 |>.differentiableWithinAt
    refine this.congr fun z hz => ?_
    rw [hσ z hz, toHom_apply]
  · intro z hz z' hz' h
    ext k
    have h1 := hcrd z hz k
    rw [h, hcrd z' hz' k] at h1
    exact (add_left_cancel h1).symm
  · intro r' hr'
    have hm : 0 < min r r' := lt_min hr hr'
    have hcont : Continuous (fun x : ι → ℂ => fun k => eval x (q k) - eval a (q k)) :=
      continuous_pi fun k => ((contDiff_mvPolynomial_eval (q k)).continuous).sub continuous_const
    have hev2 : ∀ᶠ x in nhds a, x ∈ e.source ∧
        (fun k => eval x (q k) - eval a (q k)) ∈ ball (0 : Fin m → ℂ) (min r r') := by
      refine (e.open_source.eventually_mem ha).and (hcont.continuousAt.eventually ?_)
      have h0' : (fun k => eval a (q k) - eval a (q k)) = (0 : Fin m → ℂ) := by ext k; simp
      change ∀ᶠ y in nhds (fun k => eval a (q k) - eval a (q k)), y ∈ ball (0 : Fin m → ℂ) (min r r')
      rw [h0']
      exact ball_mem_nhds _ hm
    obtain ⟨ε, hε, hx⟩ := Metric.eventually_nhds_iff.1 hev2
    refine ⟨Finset.univ.image Q.val, ε, hε, fun σ' hσ' => ?_⟩
    let x : ι → ℂ := fun i => σ' (Q.val i)
    have hxa : dist x a < ε := by
      rw [dist_pi_lt_iff hε]
      intro i
      rw [Complex.dist_eq]
      exact hσ' _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨hxs, hxb⟩ := hx hxa
    set z : Fin m → ℂ := fun k => eval x (q k) - eval a (q k) with hz
    have hzr : z ∈ ball (0 : Fin m → ℂ) r := ball_subset_ball (min_le_left _ _) hxb
    refine ⟨z, hxb, ?_⟩
    have hΦx : Φ x = ins z := by
      ext1
      · ext k; simp [ins, Φ, hz]
      · ext j; exact rel_zero Q σ' j
    have hpx : p z = x := by
      change e.symm (ins z) = x
      rw [← hΦx]
      exact e.left_inv hxs
    refine hom_ext' Q fun i => ?_
    rw [hσ z hzr, toHom_val, hpx]
end PeriodChartCalculus
end UnitarySimilitudeShimura
end
end
section
open MvPolynomial Metric
noncomputable section
namespace UnitarySimilitudeShimura
namespace PeriodChartCalculus
variable {ι : Type} [Fintype ι] {T : Type} [CommRing T] [Algebra ℂ T] {σ' : Type} [Fintype σ']

theorem exists_separatesTangentVectors (P : Algebra.SubmersivePresentation ℂ T ι σ') {m : ℕ}
    (hn : P.toPresentation.dimension = m) (σ₀ : T →ₐ[ℂ] ℂ) : ∃ u : Fin m → T, SeparatesTangentVectors σ₀ u := by
  classical
  set Q := P.toPresentation with hQ
  have hc1 : Fintype.card {i // i ∈ Set.range P.map} = Fintype.card σ' :=
    (Fintype.card_congr (Equiv.ofInjective _ P.map_inj)).symm
  have hle : Fintype.card σ' ≤ Fintype.card ι := Fintype.card_le_of_injective _ P.map_inj
  have hcard : Fintype.card {i // i ∉ Set.range P.map} = m := by
    rw [Fintype.card_subtype_compl, ← hn, Algebra.Presentation.dimension, hc1]
    simp [Nat.card_eq_fintype_card]
  let eqv : Fin m ≃ {i // i ∉ Set.range P.map} := (Fintype.equivFinOfCardEq hcard).symm
  let a : ι → ℂ := fun i => σ₀ (Q.val i)
  have hdet : ((Matrix.map P.jacobiMatrix (eval a))).det ≠ 0 := by
    have h1 : IsUnit (σ₀ P.jacobian) := P.jacobian_isUnit.map σ₀
    rw [P.jacobian_eq_jacobiMatrix_det] at h1
    have h2 := hom_eval Q σ₀ P.jacobiMatrix.det
    rw [show (Matrix.map P.jacobiMatrix (eval a)).det = eval a P.jacobiMatrix.det from
      ((eval a).map_det _).symm]
    change IsUnit (σ₀ (algebraMap Q.Ring T _)) at h1
    rw [h2] at h1
    exact h1.ne_zero
  refine ⟨fun k => Q.val (eqv k).1, fun τ hf hu b => ?_⟩
  let v : ι → ℂ := fun i => (τ (Q.val i)).snd
  have h3 : ∀ i, i ∉ Set.range P.map → v i = 0 := fun i hi => by
    have := hu (eqv.symm ⟨i, hi⟩)
    simpa [v] using this
  have h2 : ∀ j, ∑ i, eval a (pderiv i (Q.relation j)) * v i = 0 := fun j => by
    have h := snd_hom Q σ₀ τ hf (Q.relation j)
    have h0 : algebraMap Q.Ring T (Q.relation j) = 0 := by
      rw [Q.algebraMap_eq]; exact Q.aeval_val_relation j
    rw [h0, map_zero] at h
    exact h.symm
  have h4 : (fun j => v (P.map j)) = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero hdet ?_
    ext j
    refine Eq.trans ?_ (h2 j)
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, P.jacobiMatrix_apply]
    exact Fintype.sum_of_injective P.map P.map_inj _ _ (fun i hi => by simp [h3 i hi])
      (fun i => by rw [mul_comm])
  have h5 : ∀ i, v i = 0 := fun i => by
    by_cases hi : i ∈ Set.range P.map
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun h4 j
    · exact h3 i hi
  obtain ⟨q, rfl⟩ := Q.algebraMap_surjective b
  rw [snd_hom Q σ₀ τ hf]
  exact Finset.sum_eq_zero fun i _ => by
    have : (τ (Q.val i)).snd = 0 := h5 i
    rw [this, mul_zero]
end PeriodChartCalculus

theorem exists_chart_and_separatesTangentVectors (T : Type) [CommRing T] [Algebra ℂ T] (n : ℕ)
    [h : Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (σ₀ : T →ₐ[ℂ] ℂ) :
    ∃ (c : UnitaryShimuraModels.Chart T n σ₀) (u : Fin n → T), PeriodChartCalculus.SeparatesTangentVectors σ₀ u ∧
      ∀ z ∈ ball (0 : Fin n → ℂ) c.r, ∀ i, c.σ z (u i) = σ₀ (u i) + z i := by
  obtain ⟨ι, σ', _, _, P, hP⟩ := h.out
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite σ'
  obtain ⟨u, hu⟩ := PeriodChartCalculus.exists_separatesTangentVectors P hP σ₀
  obtain ⟨c, hc⟩ := PeriodChartCalculus.chart_tan P hP σ₀ u hu
  exact ⟨c, u, hu, hc⟩

theorem exists_chart_of_separatesTangentVectors (T : Type) [CommRing T] [Algebra ℂ T] (n : ℕ)
    [h : Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (σ₀ : T →ₐ[ℂ] ℂ) (u : Fin n → T)
    (hu : PeriodChartCalculus.SeparatesTangentVectors σ₀ u) :
    ∃ c : UnitaryShimuraModels.Chart T n σ₀, ∀ z ∈ ball (0 : Fin n → ℂ) c.r, ∀ i, c.σ z (u i) = σ₀ (u i) + z i := by
  obtain ⟨ι, σ', _, _, P, hP⟩ := h.out
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite σ'
  exact PeriodChartCalculus.chart_tan P hP σ₀ u hu

def PeriodChartCalculus.Chart.shrink {T : Type} [CommRing T] [Algebra ℂ T] {n : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} (c : UnitaryShimuraModels.Chart T n σ₀)
    (r : ℝ) (h0 : 0 < r) (h1 : r ≤ c.r) : UnitaryShimuraModels.Chart T n σ₀ where
  r := r
  pos := h0
  σ := c.σ
  ctr := c.ctr
  hol := fun s => (c.hol s).mono (ball_subset_ball h1)
  inj := c.inj.mono (ball_subset_ball h1)
  crd := by
    obtain ⟨t, ht⟩ := c.crd
    exact ⟨t, fun z hz => ht z (ball_subset_ball h1 hz)⟩
  nhd := fun r' hr' => by
    obtain ⟨S, ε, hε, hS⟩ := c.nhd (min r r') (lt_min h0 hr')
    refine ⟨S, ε, hε, fun σ' hσ' => ?_⟩
    obtain ⟨z, hz, e⟩ := hS σ' hσ'
    exact ⟨z, ball_subset_ball (by simp [min_le_iff, le_refl]) hz, e⟩
end UnitarySimilitudeShimura
end
end
section
open CategoryTheory AlgebraicGeometry Set Metric Module Topology UnitaryShimuraModels
open scoped Matrix
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura
namespace UniformisationPurity
variable {X : SmallScheme₄} {f : X ⟶ Sp ℂ} {N : ℕ}

theorem neg_open (Q : Matrix (Fin N) (Fin N) ℂ) : IsOpen (Neg Q) := by
  refine isOpen_lt ?_ continuous_const
  refine Complex.continuous_re.comp ?_
  exact continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)

theorem gam_countable (P : Per f N) (j : P.J) : (P.Γ j : Set (GL (Fin N) ℂ)).Countable := by
  refine (countable_iUnion fun m : ℕ => (P.disc j m).countable).mono fun γ hγ => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge (∑ a, ∑ b, ‖γ.val a b‖)
  refine mem_iUnion.2 ⟨m, hγ, fun a b => le_trans ?_ hm⟩
  exact (Finset.single_le_sum (f := fun b => ‖γ.val a b‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, ‖γ.val a b‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))

theorem chart_meagre (P : Per f N) (j j' : P.J) {n : ℕ} {r : ℝ} (hr : 0 < r)
    (v : (Fin n → ℂ) → Fin N → ℂ) (hv : DifferentiableOn ℂ v (ball 0 r))
    (hn : ∀ z ∈ ball (0 : Fin n → ℂ) r, v z ∈ Neg (P.Q j'))
    (h : n + 1 < N ∨ ∃ D, Neg (P.Q j) ⊆ closure D ∧ ∀ w ∈ D, w ∈ Neg (P.Q j) →
      ∀ z ∈ ball (0 : Fin n → ℂ) r, P.π j' (v z) ≠ P.π j w) :
    IsMeagre {w | w ∈ Neg (P.Q j) ∧ ∃ z ∈ ball (0 : Fin n → ℂ) (r / 2), P.π j' (v z) = P.π j w} := by
  have hsub : closedBall (0 : Fin n → ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  by_cases hj : j' = j
  swap
  · refine IsMeagre.empty.mono ?_
    rintro w ⟨hw, z, hz, e⟩
    exact hj ((P.eq_iff _ _ _ (hn z (hsub (ball_subset_closedBall hz))) _ hw).1 e).1
  subst hj
  let F : GL (Fin N) ℂ → ℂ × (Fin n → ℂ) → Fin N → ℂ := fun γ p => p.1 • (γ.val *ᵥ v p.2)
  have hF : ∀ γ, DifferentiableOn ℂ (F γ) (univ ×ˢ ball 0 r) := fun γ => by
    have h1 : DifferentiableOn ℂ (fun p : ℂ × (Fin n → ℂ) => p.1) (univ ×ˢ ball 0 r) := by fun_prop
    refine DifferentiableOn.smul (f := fun p : ℂ × (Fin n → ℂ) => γ.val *ᵥ v p.2) h1 ?_
    refine (LinearMap.toContinuousLinearMap (Matrix.mulVecLin γ.val)).differentiable.comp_differentiableOn
      (f := fun p : ℂ × (Fin n → ℂ) => v p.2) ?_
    exact hv.comp differentiableOn_snd fun p hp => hp.2
  let K : GL (Fin N) ℂ → ℕ → Set (Fin N → ℂ) := fun γ m =>
    F γ '' (closedBall 0 m ×ˢ closedBall 0 (r / 2))
  have hss : ∀ m : ℕ, (closedBall (0 : ℂ) m ×ˢ closedBall (0 : Fin n → ℂ) (r / 2)) ⊆ univ ×ˢ ball 0 r :=
    fun m => prod_mono (subset_univ _) hsub
  have hK : ∀ γ m, IsClosed (K γ m) := fun γ m =>
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((hF γ).continuousOn.mono (hss m))).isClosed
  have hM : ∀ γ ∈ (P.Γ j' : Set (GL (Fin N) ℂ)), IsMeagre (⋃ m, K γ m ∩ Neg (P.Q j')) := fun γ hγ => by
    refine isMeagre_iUnion fun m => meagre_of (hK γ m) ?_
    rcases h with h | ⟨D, hD, h⟩
    · rw [int_empty _ (F γ) _ (((hF γ).mono (hss m)).restrictScalars ℝ), empty_inter]
      rw [finrank_real_of_complex, finrank_real_of_complex]
      simp
      omega
    · rw [eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨u, ⟨hu1, hu2⟩, huD⟩ := mem_closure_iff.1 (hD hw.2) _
        (isOpen_interior.inter (neg_open _)) hw
      obtain ⟨⟨c, z⟩, hz, rfl⟩ := interior_subset hu1
      refine h _ huD hu2 z (hsub hz.2) ?_
      exact (P.eq_iff _ _ _ (hn z (hsub hz.2)) _ hu2).2 ⟨rfl, γ, hγ, c, rfl⟩
  refine (isMeagre_biUnion (gam_countable P j') hM).mono ?_
  rintro w ⟨hw, z, hz, e⟩
  obtain ⟨-, γ, hγ, c, rfl⟩ := (P.eq_iff _ _ _ (hn z (hsub (ball_subset_closedBall hz))) _ hw).1 e
  obtain ⟨m, hm⟩ := exists_nat_ge ‖c‖
  refine mem_biUnion hγ (mem_iUnion.2 ⟨m, ⟨(c, z), ⟨by simpa using hm, ball_subset_closedBall hz⟩, rfl⟩, hw⟩)

theorem aff_meagre (P : Per f N) (j : P.J) (T : Type) [CommRing T] [Algebra ℂ T]
    [Algebra.FiniteType ℂ T] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T]
    (a : Sp T ⟶ X) (ha : a ≫ f = spm (algebraMap ℂ T))
    (h : n + 1 < N ∨ ∃ D, Neg (P.Q j) ⊆ closure D ∧ ∀ w ∈ D, w ∈ Neg (P.Q j) →
      ∀ σ : T →ₐ[ℂ] ℂ, spm σ.toRingHom ≫ a ≠ P.π j w) :
    IsMeagre {w | w ∈ Neg (P.Q j) ∧ ∃ σ : T →ₐ[ℂ] ℂ, spm σ.toRingHom ≫ a = P.π j w} := by
  choose c jj v hv hz using fun σ₀ => P.hol T n a σ₀ ha
  obtain ⟨C, hC, hU⟩ := cov T (fun σ₀ => (c σ₀).σ '' ball 0 ((c σ₀).r / 2)) fun σ₀ => by
    obtain ⟨S, ε, hε, H⟩ := (c σ₀).nhd ((c σ₀).r / 2) (half_pos (c σ₀).pos)
    refine ⟨S, ε, hε, fun σ hσ => ?_⟩
    obtain ⟨z, hz, e⟩ := H σ hσ
    exact ⟨z, ball_subset_ball (min_le_right _ _) hz, e⟩
  refine (isMeagre_biUnion hC fun σ₀ _ => chart_meagre P j (jj σ₀) (c σ₀).pos (v σ₀) (hv σ₀)
    (fun z h => (hz σ₀ z h).1) ?_).mono ?_
  · refine h.imp id ?_
    rintro ⟨D, hD, h⟩
    refine ⟨D, hD, fun w hw hw' z hz' => ?_⟩
    rw [(hz σ₀ z hz').2]
    exact h w hw hw' _
  · rintro w ⟨hw, σ, e⟩
    obtain ⟨σ₀, h0, z, hz', rfl⟩ := mem_iUnion₂.1 (hU ▸ mem_univ σ : σ ∈ ⋃ x ∈ C, _)
    refine mem_biUnion h0 ⟨hw, z, hz', ?_⟩
    rw [(hz σ₀ z (ball_subset_ball (half_le_self (c σ₀).pos.le) hz')).2, e]
end UniformisationPurity
end UnitarySimilitudeShimura
end
end
section
open CategoryTheory AlgebraicGeometry Set Topology UnitaryShimuraModels
open scoped Matrix
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura
namespace UniformisationPurity
variable {X : SmallScheme₄} {f : X ⟶ Sp ℂ} {N : ℕ}

def IsMeagreConeAbove (P : Per f N) (j : P.J) (S : Set X) : Prop :=
  IsMeagre {w | w ∈ Neg (P.Q j) ∧ pt (P.π j w) ∈ S}

theorem isMeagreConeAbove_union (P : Per f N) (j : P.J) {s t : Set X} (hs : IsMeagreConeAbove P j s) (ht : IsMeagreConeAbove P j t) :
    IsMeagreConeAbove P j (s ∪ t) :=
  (IsMeagre.union hs ht).mono fun _ hw => hw.2.imp (fun h => ⟨hw.1, h⟩) fun h => ⟨hw.1, h⟩

theorem isMeagreConeAbove_of_locally [IsNoetherian X] (P : Per f N) (j : P.J) (S : Set X)
    (h : ∀ p ∈ S, ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ IsMeagreConeAbove P j (O ∩ S)) : IsMeagreConeAbove P j S := by
  refine (TopologicalSpace.NoetherianSpace.isCompact S).induction_on (p := IsMeagreConeAbove P j) ?_ ?_ ?_ ?_
  · exact IsMeagre.empty.mono fun _ hw => hw.2
  · exact fun s t hst ht => IsMeagre.mono (fun _ hw => And.intro hw.1 (hst hw.2)) ht
  · exact fun s t => isMeagreConeAbove_union P j
  · intro p hp
    obtain ⟨O, h1, h2, h3⟩ := h p hp
    exact ⟨_, Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (h1.mem_nhds h2)) self_mem_nhdsWithin, h3⟩

def SmoothLocusOfDim (f : X ⟶ Sp ℂ) (d : ℕ) : Set X :=
  {p | ∃ U : X.Opens, p ∈ U ∧ SmoothOfRelativeDimension d (U.ι ≫ f)}

theorem isOpen_smoothLocus₂ (d : ℕ) : IsOpen (SmoothLocusOfDim f d) :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨U, h1, h2⟩ => ⟨U, fun _ hq => ⟨U, hq, h2⟩, U.2, h1⟩

theorem smAt_iff_pt_mem_Sm (d : ℕ) (x : Sp ℂ ⟶ X) : IsSmoothOfDimAt f d x ↔ pt x ∈ SmoothLocusOfDim f d := by
  simp only [IsSmoothOfDimAt, SmoothLocusOfDim, le_iff, mem_ofPred_eq]

theorem isMeagreConeAbove_smoothLocus [IsNoetherian X] [LocallyOfFiniteType f] (P : Per f N) (j : P.J) (d : ℕ)
    (hd : d + 1 < N) : IsMeagreConeAbove P j (SmoothLocusOfDim f d) := by
  refine isMeagreConeAbove_of_locally P j _ ?_
  rintro p ⟨U, hp, hU⟩
  obtain ⟨A, _, _, a, _, ⟨q, hq⟩, ha, hs⟩ := std_rel (U.ι ≫ f) d ⟨p, hp⟩
  rw [← Category.assoc] at ha
  haveI := finiteType_of_isOpenImmersion (a ≫ U.ι) ha
  refine ⟨range (a ≫ U.ι), (a ≫ U.ι).isOpenEmbedding.isOpen_range, ⟨q, ?_⟩, ?_⟩
  · change U.ι (a q) = p
    rw [hq]; rfl
  · exact (aff_meagre P j A d _ ha (Or.inl hd)).mono fun w hw =>
      And.intro hw.1 (factor _ ha _ (P.ovr j w hw.1) hw.2.1)

theorem isMeagreConeAbove_of_isClosed [IsNoetherian X] [LocallyOfFiniteType f] (P : Per f N) (j : P.J) (S : Set X)
    (hS : IsClosed S) (D : Set (Fin N → ℂ)) (hD : Neg (P.Q j) ⊆ closure D)
    (h : ∀ w ∈ D, w ∈ Neg (P.Q j) → pt (P.π j w) ∉ S) : IsMeagreConeAbove P j S := by
  refine isMeagreConeAbove_of_locally P j _ fun p _ => ?_
  obtain ⟨A, _, _, a, _, hp, ha⟩ := aff_ex f p
  haveI := finiteType_of_isOpenImmersion a ha
  refine ⟨range a, a.isOpenEmbedding.isOpen_range, hp, ?_⟩
  have hc : IsClosed (X := PrimeSpectrum A) (a ⁻¹' S) := hS.preimage a.continuous
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hc
  have key : ∀ σ : A →ₐ[ℂ] ℂ, pt (spm σ.toRingHom ≫ a) ∈ S ↔ ∀ b ∈ I, σ b = 0 := fun σ => by
    rw [pt_comp]
    refine Iff.trans (Set.ext_iff.1 hI (pt (spm σ.toRingHom))) ?_
    refine forall₂_congr fun b _ => ?_
    change σ b ∈ IsLocalRing.maximalIdeal ℂ ↔ _
    simp
  have := strat A (fun s => IsMeagre {w | w ∈ Neg (P.Q j) ∧ ∃ σ ∈ s, spm σ.toRingHom ≫ a = P.π j w})
    (IsMeagre.empty.mono fun _ ⟨_, _, h, _⟩ => h)
    (fun s t hst ht => IsMeagre.mono (fun _ ⟨h1, σ, h2, h3⟩ => by exact ⟨h1, σ, hst h2, h3⟩) ht)
    (fun s t hs ht => (IsMeagre.union hs ht).mono fun _ ⟨h1, σ, h2, h3⟩ =>
      h2.imp (fun h => ⟨h1, σ, h, h3⟩) fun h => ⟨h1, σ, h, h3⟩) I
    (fun T _ _ _ n _ φ hφ => by
      have e : ∀ σ : T →ₐ[ℂ] ℂ, spm σ.toRingHom ≫ spm φ.toRingHom ≫ a =
          spm (σ.comp φ).toRingHom ≫ a := fun σ => by
        rw [← Category.assoc, ← Spec.map_comp]; rfl
      refine (aff_meagre P j T n (spm φ.toRingHom ≫ a) (by rw [Category.assoc, ha, spm_algHom_comp_spm_algebraMap])
        (Or.inr ⟨D, hD, fun w hw hw' σ hσ => h w hw hw' ?_⟩)).mono ?_
      · rw [← hσ, e, key]
        intro b hb
        simp [hφ b hb]
      · rintro w ⟨h1, _, ⟨σ, rfl⟩, h3⟩
        exact ⟨h1, σ, (e σ).trans h3⟩) I le_rfl
  refine this.mono ?_
  rintro w ⟨hw, h1, h2⟩
  obtain ⟨σ, hσ⟩ := factor a ha _ (P.ovr j w hw) h1
  exact ⟨hw, σ, (key σ).1 (hσ ▸ h2), hσ⟩
end UniformisationPurity

open UniformisationPurity in
theorem pure : UnitaryShimuraModels.Pure := by
  intro X f _ _ _ N P Δ hΔ hden Z hZ
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  obtain ⟨d, x, hx, hsm, hd⟩ := start f Z hZ
  refine le_trans ?_ hd
  by_contra hlt
  have hd' : d + 1 < N := by
    have : ¬ N - 1 ≤ d := fun h => hlt (by exact_mod_cast h)
    omega
  obtain ⟨j, v, hv, rfl⟩ := P.surj x hx
  have h1 := isMeagreConeAbove_smoothLocus P j d hd'
  have h2 := isMeagreConeAbove_of_isClosed P j _ (isOpen_smoothLocus₂ (f := f) d).isClosed_compl _ (hden j v hv) (by
    rintro _ ⟨g, hg, c, -, rfl⟩ hw
    obtain ⟨h3, h4⟩ := hΔ j g hg v hv
    rw [← (P.eq_iff j j _ h3 _ hw).2 ⟨rfl, 1, one_mem _, c, by simp⟩]
    exact fun h => h ((smAt_iff_pt_mem_Sm d _).1 (h4 d hsm)))
  have h3 := isMeagreConeAbove_union P j h1 h2
  rw [union_compl_self] at h3
  exact not_isMeagre_of_isOpen (neg_open _) ⟨v, hv⟩ (IsMeagre.mono (fun w hw => And.intro hw trivial) h3)
end UnitarySimilitudeShimura
end
end
