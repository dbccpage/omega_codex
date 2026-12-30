import Gln.AlgebraicGeometry.Flattening.BlowupStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace FlatteningTheory.Proper

lemma factor {C R K : Type u} [CommRing C] [CommRing R] [CommRing K] (f : C →+* K) (ι : R →+* K)
    (hι : Function.Injective ι) (h : ∀ x, f x ∈ ι.range) : ∃ g : C →+* R, ι.comp g = f := by
  let e := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun x y h => hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (f.codRestrict ι.range h),
    RingHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply ⟨f x, h x⟩)⟩

variable {A : Type u} [CommRing A] {J : Ideal A}

lemma exists_blowupAlg_mul_eq_of_mem (a : A) {j : A} (hj : j ∈ J) :
    ∃ x : blowupAlg J a, algebraMap A _ a * x = algebraMap A _ j := by
  have e : algebraMap A (Localization.Away a) a *
      (IsLocalization.Away.invSelf a * algebraMap A _ j) = algebraMap A _ j := by
    rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  exact ⟨⟨_, Algebra.subset_adjoin ⟨j, hj, e⟩⟩, Subtype.ext e⟩

lemma reg (a : A) : algebraMap A (blowupAlg J a) a ∈ (blowupAlg J a)⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  exact Subtype.ext ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a)
    a).mul_right_eq_zero.1 (congrArg Subtype.val hx))

lemma gen (a : A) {T : Set A} (hT : Ideal.span T = J) (S : Subring (blowupAlg J a))
    (h0 : ∀ r, algebraMap A _ r ∈ S)
    (h1 : ∀ t ∈ T, ∀ x, algebraMap A _ a * x = algebraMap A _ t → x ∈ S) (x : blowupAlg J a) :
    x ∈ S := by
  have h2 : ∀ j ∈ Ideal.span T, ∃ x ∈ S, algebraMap A _ a * x = algebraMap A _ j := by
    intro j hj
    induction hj using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x, hx⟩ := exists_blowupAlg_mul_eq_of_mem (J := J) a (hT ▸ Ideal.subset_span ht)
      exact ⟨x, h1 t ht x hx, hx⟩
    | zero => exact ⟨0, S.zero_mem, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨x, hx, e⟩ := hu
      obtain ⟨y, hy, e'⟩ := hv
      exact ⟨x + y, S.add_mem hx hy, by rw [mul_add, e, e', map_add]⟩
    | smul r u _ hu =>
      obtain ⟨x, hx, e⟩ := hu
      exact ⟨_, S.mul_mem (h0 r) hx, by rw [smul_eq_mul, map_mul, ← e]; ring⟩
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, e⟩ := id hx
    obtain ⟨y, hy, e'⟩ := h2 j (hT ▸ hj)
    have : (⟨x, Algebra.subset_adjoin hx⟩ : blowupAlg J a) = y :=
      (mul_cancel_left_mem_nonZeroDivisors (reg a)).1 (e' ▸ Subtype.ext e)
    exact this ▸ hy
  | algebraMap r => exact h0 r
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | mul x y _ _ hx hy => exact S.mul_mem hx hy

lemma ft (a : A) (hJ : J.FG) : Algebra.FiniteType A (blowupAlg J a) := by
  obtain ⟨T, hT⟩ := hJ
  have hf : ((fun x : blowupAlg J a => algebraMap A _ a * x) ⁻¹' (algebraMap A _ '' T)).Finite :=
    (T.finite_toSet.image _).preimage fun x _ y _ h =>
      (mul_cancel_left_mem_nonZeroDivisors (reg a)).1 h
  refine ⟨Subalgebra.fg_def.2 ⟨_, hf, top_le_iff.1 fun x _ => ?_⟩⟩
  exact gen a hT (Algebra.adjoin A _).toSubring (fun r => Subalgebra.algebraMap_mem _ r)
    (fun t ht x hx => Algebra.subset_adjoin (by exact ⟨t, ht, hx.symm⟩)) x

lemma lift (a : A) {D : Type u} [CommRing D] (ρ : A →+* D) (ha : ρ a ∈ D⁰)
    (h : ∀ j ∈ J, ∃ d, ρ a * d = ρ j) :
    ∃ ψ : blowupAlg J a →+* D, ψ.comp (algebraMap A _) = ρ := by
  let ι := algebraMap D (Localization.Away (ρ a))
  have hι : Function.Injective ι :=
    IsLocalization.injective (M := Submonoid.powers (ρ a)) _ (Submonoid.powers_le.2 ha)
  have hu : IsUnit (ι.comp ρ a) := IsLocalization.Away.algebraMap_isUnit (ρ a)
  let f : blowupAlg J a →+* _ :=
    (IsLocalization.Away.lift (S := Localization.Away a) a hu).comp (blowupAlg J a).val.toRingHom
  have hf : ∀ r, f (algebraMap A _ r) = ι (ρ r) := fun r =>
    IsLocalization.Away.lift_eq (S := Localization.Away a) a hu r
  obtain ⟨g, hg⟩ := factor f ι hι fun x => gen a (Ideal.span_eq J) (ι.range.comap f)
    (fun r => ⟨ρ r, (hf r).symm⟩) (fun t ht x hx => by
      obtain ⟨d, hd⟩ := h t ht
      refine ⟨d, hu.mul_left_cancel ?_⟩
      rw [RingHom.comp_apply, ← map_mul, hd, ← hf, ← hf, ← map_mul, hx]) x
  exact ⟨g, RingHom.ext fun r => hι ((RingHom.congr_fun hg _).trans (hf r))⟩

noncomputable abbrev sp {C D : Type u} [CommRing C] [CommRing D] (φ : C →+* D) :
    Spec (.of D) ⟶ Spec (.of C) := Spec.map (CommRingCat.ofHom φ)

section
variable {C D E : Type u} [CommRing C] [CommRing D] [CommRing E]

@[reassoc] lemma sp_comp (φ : C →+* D) (ψ : D →+* E) : sp ψ ≫ sp φ = sp (ψ.comp φ) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

lemma specMap_inj₃ {φ ψ : C →+* D} (h : sp φ = sp ψ) : φ = ψ :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

lemma specMap_surj (h : Spec (.of D) ⟶ Spec (.of C)) : ∃ φ : C →+* D, sp φ = h :=
  ⟨(Spec.preimage h).hom, by simp [sp]⟩

lemma chart {X : Scheme.{u}} (c : Spec (.of C) ⟶ X) [IsOpenImmersion c] (l : Spec (.of D) ⟶ X)
    (h : Set.range l ⊆ Set.range c) : ∃ φ : C →+* D, sp φ ≫ c = l := by
  obtain ⟨φ, hφ⟩ := specMap_surj (IsOpenImmersion.lift c l h)
  exact ⟨φ, by rw [hφ, IsOpenImmersion.lift_fac]⟩

lemma chart' [IsLocalRing D] {X : Scheme.{u}} (c : Spec (.of C) ⟶ X) [IsOpenImmersion c]
    (l : Spec (.of D) ⟶ X) (h : l (IsLocalRing.closedPoint D) ∈ Set.range c) :
    ∃ φ : C →+* D, sp φ ≫ c = l := by
  refine chart c l ?_
  rintro _ ⟨z, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint z).map l.continuous).mem_open
    c.isOpenEmbedding.isOpen_range h

end

structure Dat {X : Scheme.{u}} (p : X ⟶ Spec (.of A))
    (c : ∀ a : J, Spec (.of (blowupAlg J a.1)) ⟶ X) : Prop where
  op : ∀ a, IsOpenImmersion (c a)
  comm : ∀ a, c a ≫ p = sp (algebraMap A _)
  uniq : ∀ (Y : Scheme.{u}) (h h' : Y ⟶ X), IsOpenImmersion h → h ≫ p = h' ≫ p → h = h'
  cov : ∀ T : Set A, Ideal.span T = J → ∀ y : X, ∃ a : J, a.1 ∈ T ∧ y ∈ Set.range (c a)

variable {X : Scheme.{u}} {p : X ⟶ Spec (.of A)} {c : ∀ a : J, Spec (.of (blowupAlg J a.1)) ⟶ X}

lemma algebraMap_mem_nonZeroDivisors_away (a : A) (s : blowupAlg J a) :
    algebraMap _ (Localization.Away s) (algebraMap A (blowupAlg J a) a) ∈ (Localization.Away s)⁰ :=
  IsLocalization.map_nonZeroDivisors_le (Submonoid.powers s) _ ⟨_, reg a, rfl⟩

lemma trans (H : Dat p c) (a a' : J) {e : blowupAlg J a.1}
    (he : algebraMap A _ a.1 * e = algebraMap A _ a'.1) {R : Type u} [CommRing R]
    (φ : blowupAlg J a.1 →+* R) (hu : IsUnit (φ e)) :
    ∃ φ' : blowupAlg J a'.1 →+* R, sp φ' ≫ c a' = sp φ ≫ c a ∧
      ∀ j x x', algebraMap A _ a.1 * x = algebraMap A _ j →
        algebraMap A _ a'.1 * x' = algebraMap A _ j → φ' x' * φ e = φ x := by
  let π := algebraMap (blowupAlg J a.1) (Localization.Away e)
  have ha : π (algebraMap A _ a.1) ∈ (Localization.Away e)⁰ := algebraMap_mem_nonZeroDivisors_away a.1 e
  have hue : IsUnit (π e) := IsLocalization.Away.algebraMap_isUnit e
  obtain ⟨v, hv⟩ := hue.exists_right_inv
  obtain ⟨ψ, hψ⟩ := lift (J := J) a'.1 (π.comp (algebraMap A _))
    (by rw [RingHom.comp_apply, ← he, map_mul]; exact mul_mem ha hue.mem_nonZeroDivisors)
    (fun j hj => by
      obtain ⟨x, hx⟩ := exists_blowupAlg_mul_eq_of_mem (J := J) a.1 hj
      refine ⟨v * π x, ?_⟩
      simp only [RingHom.comp_apply, ← he, ← hx, map_mul]
      linear_combination π (algebraMap A _ a.1) * π x * hv)
  have := H.op a
  have : IsOpenImmersion (sp π) := IsOpenImmersion.of_isLocalization e
  have h1 : sp π ≫ c a = sp ψ ≫ c a' := H.uniq _ _ _ inferInstance (by
    rw [Category.assoc, Category.assoc, H.comm, H.comm, sp_comp, sp_comp, hψ])
  let θ := IsLocalization.Away.lift (S := Localization.Away e) e hu
  have hθ : θ.comp π = φ := IsLocalization.Away.lift_comp e hu
  refine ⟨θ.comp ψ, by rw [← sp_comp_assoc, ← h1, sp_comp_assoc, hθ], fun j x x' hx hx' => ?_⟩
  have h2 : ∀ r, ψ (algebraMap A _ r) = π (algebraMap A _ r) := fun r => RingHom.congr_fun hψ r
  have h3 : ψ x' * π e = π x := by
    refine (mul_cancel_left_mem_nonZeroDivisors ha).1 ?_
    rw [← map_mul π, hx, ← h2 j, ← hx', map_mul, h2, ← he, map_mul]; ring
  rw [← hθ]
  simp only [RingHom.comp_apply, ← h3, map_mul]

lemma notMem_asIdeal_of_mem_chart_overlap (H : Dat p c) (a a' : J) {e : blowupAlg J a.1}
    (he : algebraMap A _ a.1 * e = algebraMap A _ a'.1) (y : PrimeSpectrum (blowupAlg J a.1))
    (hy : c a y ∈ Set.range (c a')) : e ∉ y.asIdeal := by
  have := H.op a'
  obtain ⟨_, ⟨s, rfl⟩, hs, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := y)
      (u := c a ⁻¹' Set.range (c a')) hy ((c a').isOpenEmbedding.isOpen_range.preimage (c a).continuous)
  let π := algebraMap (blowupAlg J a.1) (Localization.Away s)
  have hr := PrimeSpectrum.localization_away_comap_range (Localization.Away s) s
  obtain ⟨α, hα⟩ := chart (c a') (sp π ≫ c a) (by
    rintro _ ⟨z, rfl⟩
    exact hsub (hr.le ⟨z, rfl⟩))
  have h1 := congrArg (· ≫ p) hα
  simp only [Category.assoc, H.comm, sp_comp] at h1
  have h2 : ∀ r, α (algebraMap A _ r) = π (algebraMap A _ r) := fun r =>
    RingHom.congr_fun (specMap_inj₃ h1) r
  obtain ⟨x, hx⟩ := exists_blowupAlg_mul_eq_of_mem (J := J) a'.1 a.2
  have h3 : π e * α x = 1 := by
    refine (mul_cancel_left_mem_nonZeroDivisors (algebraMap_mem_nonZeroDivisors_away a.1 s)).1 ?_
    rw [← mul_assoc, ← map_mul, he, mul_one]
    exact (congrArg (· * α x) (h2 _).symm).trans (by rw [← map_mul, hx, h2])
  obtain ⟨z, rfl⟩ := hr.ge hs
  exact fun h => z.2.ne_top ((Ideal.eq_top_iff_one _).2 (h3 ▸ Ideal.mul_mem_right _ _ h))

lemma qs (H : Dat p c) : QuasiSeparatedSpace X := by
  have := H.op
  refine Scheme.quasiSeparatedSpace_of_isOpenCover (fun a => (c a).opensRange) ?_
    (fun a => isAffineOpen_opensRange _) fun a a' => ?_
  · refine top_le_iff.1 fun y _ => ?_
    obtain ⟨a, -, h⟩ := H.cov J (Ideal.span_eq J) y
    exact Opens.mem_iSup.2 ⟨a, h⟩
  obtain ⟨e, he⟩ := exists_blowupAlg_mul_eq_of_mem (J := J) a.1 a'.2
  obtain ⟨φ, hφ, -⟩ := trans H a a' he (algebraMap _ (Localization.Away e))
    (IsLocalization.Away.algebraMap_isUnit e)
  convert isCompact_range (sp φ ≫ c a').continuous
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨z, rfl⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away e) e).ge
      (notMem_asIdeal_of_mem_chart_overlap H a a' he y hy)
    exact ⟨z, by rw [hφ]; rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨by rw [hφ]; exact ⟨_, rfl⟩, _, rfl⟩

lemma valuativeCriterion_uniqueness_of_dat (H : Dat p c) : ValuativeCriterion.Uniqueness p := by
  rintro ⟨R, K, i₁, i₂, sq⟩
  refine ⟨fun ⟨l, h1, _⟩ ⟨l', h1', _⟩ => CommSq.LiftStruct.ext ?_⟩
  have := H.op
  have hι := IsFractionRing.injective R K
  obtain ⟨a, -, h⟩ := H.cov J (Ideal.span_eq J) (l (IsLocalRing.closedPoint R))
  obtain ⟨a', -, h'⟩ := H.cov J (Ideal.span_eq J) (l' (IsLocalRing.closedPoint R))
  obtain ⟨φ, rfl⟩ := chart' (c a) l h
  obtain ⟨φ', rfl⟩ := chart' (c a') l' h'
  have h2 : sp ((algebraMap R K).comp φ) ≫ c a = sp ((algebraMap R K).comp φ') ≫ c a' := by
    rw [← sp_comp_assoc, ← sp_comp_assoc]; exact h1.trans h1'.symm
  obtain ⟨e, he⟩ := exists_blowupAlg_mul_eq_of_mem (J := J) a.1 a'.2
  obtain ⟨x, hx⟩ := exists_blowupAlg_mul_eq_of_mem (J := J) a'.1 a.2
  have h3 : (algebraMap R K).comp φ e ≠ 0 := fun h0 =>
    notMem_asIdeal_of_mem_chart_overlap H a a' he (sp ((algebraMap R K).comp φ) (IsLocalRing.closedPoint K))
      ⟨_, (congrArg (fun f : Spec (.of K) ⟶ X => f (IsLocalRing.closedPoint K)) h2).symm⟩
      (show (algebraMap R K).comp φ e ∈ (IsLocalRing.closedPoint K).asIdeal from h0 ▸ zero_mem _)
  obtain ⟨ψ, hψ, h4⟩ := trans H a a' he _ h3.isUnit
  obtain rfl := specMap_inj₃ ((cancel_mono (c a')).1 (hψ.trans h2))
  have h5 : φ' x * φ e = 1 := hι (by simpa using h4 a.1 1 x (mul_one _) hx)
  obtain ⟨χ, hχ, -⟩ := trans H a a' he φ (IsUnit.of_mul_eq_one_right _ h5)
  have h6 : (algebraMap R K).comp χ = (algebraMap R K).comp φ' := specMap_inj₃ ((cancel_mono (c a')).1 (by
    rw [← h2, ← sp_comp_assoc, hχ, sp_comp_assoc]))
  obtain rfl : χ = φ' := RingHom.ext fun z => hι (RingHom.congr_fun h6 z)
  exact hχ.symm

lemma valuativeCriterion_existence_of_fg (H : Dat p c) (hJ : J.FG) : ValuativeCriterion.Existence p := by
  rintro ⟨R, K, i₁, i₂, sq⟩
  obtain ⟨T, hT⟩ := hJ
  have := H.op
  have hι := IsFractionRing.injective R K
  obtain ⟨a, haT, h⟩ := H.cov T hT (i₁ (IsLocalRing.closedPoint K))
  obtain ⟨φ, rfl⟩ := chart' (c a) i₁ h
  obtain ⟨ρ, rfl⟩ := specMap_surj i₂
  choose q hq using fun j : J => exists_blowupAlg_mul_eq_of_mem (J := J) a.1 j.2
  obtain ⟨a', -, hmax⟩ := Set.exists_max_image (Subtype.val ⁻¹' (T : Set A) : Set J)
    (fun j => ValuationRing.valuation R K (φ (q j)))
    (T.finite_toSet.preimage Subtype.val_injective.injOn) ⟨a, haT⟩
  have h1 : q a = 1 := (mul_cancel_left_mem_nonZeroDivisors (reg a.1)).1 (by rw [hq, mul_one])
  have h2 : 0 < ValuationRing.valuation R K (φ (q a')) :=
    lt_of_lt_of_le (by simp [h1]) (hmax a haT)
  obtain ⟨ψ, hψ, h4⟩ := trans H a a' (hq a') φ (Ne.isUnit fun h0 => by simp [h0] at h2)
  have h3 : ψ.comp (algebraMap A _) = (algebraMap R K).comp ρ := specMap_inj₃ (by
    rw [← sp_comp, ← sp_comp, ← H.comm, ← Category.assoc, hψ]; exact sq.w)
  obtain ⟨χ, rfl⟩ := factor ψ (algebraMap R K) hι fun x =>
    gen a'.1 hT ((algebraMap R K).range.comap ψ) (fun r => ⟨ρ r, (RingHom.congr_fun h3 r).symm⟩)
      (fun t ht x hx => by
        have ht' : t ∈ J := hT ▸ Ideal.subset_span ht
        have h5 := hmax ⟨t, ht'⟩ ht
        rw [← h4 t _ x (hq ⟨t, ht'⟩) hx, map_mul] at h5
        exact (ValuationRing.mem_integer_iff R K _).1 ((mul_le_iff_le_one_left h2).1 h5)) x
  have h6 : χ.comp (algebraMap A _) = ρ := RingHom.ext fun r => hι (RingHom.congr_fun h3 r)
  exact ⟨⟨sp χ ≫ c a', (sp_comp_assoc _ _ _).trans hψ, by
    rw [Category.assoc, H.comm, sp_comp, h6]⟩⟩

lemma proper (H : Dat p c) (hJ : J.FG) : IsProper p := by
  have := H.op
  have := qs H
  have : CompactSpace X := by
    obtain ⟨T, hT⟩ := hJ
    refine ⟨?_⟩
    convert (T.finite_toSet.preimage (f := (Subtype.val : J → A))
      Subtype.val_injective.injOn).isCompact_biUnion fun a _ => isCompact_range (c a).continuous
    refine (Set.eq_univ_of_forall fun y => ?_).symm
    obtain ⟨a, ha, h⟩ := H.cov T hT y
    exact Set.mem_biUnion ha h
  have h1 : ∀ a : J, LocallyOfFiniteType (c a ≫ p) := fun a => by
    rw [H.comm]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 (ft a.1 hJ))
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : LocallyOfFiniteType p := IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
    (Scheme.Cover.mkOfCovers J _ c (fun y => (H.cov J (Ideal.span_eq J) y).imp fun _ h => h.2) H.op)
    h1
  exact IsProper.of_valuativeCriterion p (ValuativeCriterion.iff.2 ⟨valuativeCriterion_existence_of_fg H hJ, valuativeCriterion_uniqueness_of_dat H⟩)

end FlatteningTheory.Proper

namespace FlatteningTheory

open Proper

theorem rowProper (hCart : CartierLocalCriterion.{u}) : RowProper.{u} := by
  intro S S' I b hb hc hf
  have ho : ∀ V : S.affineOpens, IsOpenImmersion V.2.fromSpec := fun V =>
    IsAffineOpen.isOpenImmersion_fromSpec V.2
  suffices h : ∀ V : S.affineOpens, IsProper (pullback.snd b V.2.fromSpec) by
    refine IsZariskiLocalAtTarget.of_openCover (P := @IsProper)
      (Scheme.Cover.mkOfCovers S.affineOpens _ (fun V => V.2.fromSpec) (fun x => ?_) ho) h
    obtain ⟨_, ⟨V, hV, rfl⟩, hx, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact ⟨⟨V, hV⟩, hV.range_fromSpec.ge hx⟩
  intro V
  obtain ⟨c, h1, h2⟩ := hc V
  obtain ⟨c', e1, e2⟩ : ∃ c' : ∀ a : I.ideal V,
      Spec (.of (blowupAlg (I.ideal V) a.1)) ⟶ pullback b V.2.fromSpec,
      (∀ a, c' a ≫ pullback.fst b V.2.fromSpec = c a) ∧
      ∀ a, c' a ≫ pullback.snd b V.2.fromSpec = sp (algebraMap Γ(S, V.1) _) :=
    ⟨fun a => pullback.lift (c a) (sp (algebraMap Γ(S, V.1) _)) (h1 a).2,
      fun a => pullback.lift_fst _ _ _, fun a => pullback.lift_snd _ _ _⟩
  refine proper (A := Γ(S, V.1)) (p := pullback.snd b V.2.fromSpec) (c := c')
    ⟨fun a => ?_, e2, fun Y h h' hh e => ?_, fun T hT y => ?_⟩ (hf V)
  · have : IsOpenImmersion (c' a ≫ pullback.fst b V.2.fromSpec) := (e1 a).symm ▸ (h1 a).1
    exact IsOpenImmersion.of_comp _ (pullback.fst b V.2.fromSpec)
  · have hK := (hCart S' (I.comap b)).2.1 Y (h ≫ pullback.fst b V.2.fromSpec) hb.cartier
    rw [← Scheme.IdealSheafData.comap_comp] at hK
    refine pullback.hom_ext ((hb.univ Y _ hK).unique rfl ?_) e
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, e]
  · obtain ⟨a, ha, z, hz⟩ := h2 T hT (pullback.fst b V.2.fromSpec y) (by
      rw [← Scheme.Hom.comp_apply, pullback.condition]
      exact V.2.range_fromSpec.le ⟨_, rfl⟩)
    refine ⟨a, ha, z, (pullback.fst b V.2.fromSpec).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, e1, hz]

end FlatteningTheory
