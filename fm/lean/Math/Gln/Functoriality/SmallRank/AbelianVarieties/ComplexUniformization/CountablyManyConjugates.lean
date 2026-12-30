import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DiscreteValuationRings.DominatingLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.DominatingDiscreteValuationRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.UniversallyClosedAffineSpace
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Gluing.GluingOverAffineOpens
section
open CategoryTheory AlgebraicGeometry Cardinal
noncomputable section
namespace UnitaryShimuraModels
namespace UniformisationClosure
variable {F : Type} [Field F] [IsAlgClosed F] [Countable F]

theorem exists_embeddings (φ₀ : F →+* ℂ) (t : ℂ) (ht : t ∉ φ₀.range) :
    ¬ ({z | ∃ α : ℂ →+* ℂ, α.comp φ₀ = φ₀ ∧ α t = z} : Set ℂ).Countable := by
  let _ := φ₀.toAlgebra
  have hal : ∀ a : F, algebraMap F ℂ a = φ₀ a := fun _ => rfl
  have htr : Transcendental F t := by
    intro h
    have hi := h.isIntegral
    have h1 := IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible hi)
    exact ht (minpoly.mem_range_of_degree_eq_one F t h1)
  have hs : AlgebraicIndepOn F id ({t} : Set ℂ) :=
    (algebraicIndependent_unique_type_iff (ι := ({t} : Set ℂ))).2 htr
  obtain ⟨b, htb, hb⟩ := exists_isTranscendenceBasis_superset hs
  have htm : t ∈ b := htb rfl
  have hunc : ¬ b.Countable := by
    intro hc
    have : Countable b := hc
    have h1 : Countable (MvPolynomial b F) := by
      have := MvPolynomial.cardinalMk_le_max (σ := b) (R := F)
      rw [← Cardinal.mk_le_aleph0_iff]
      refine this.trans ?_
      simp [Cardinal.mk_le_aleph0]
    have h2 : Countable (Algebra.adjoin F (Set.range ((↑) : b → ℂ))) :=
      hb.1.aevalEquiv.symm.injective.countable
    have := hb.isAlgebraic
    have h3 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin F (Set.range ((↑) : b → ℂ))) ℂ
    rw [Cardinal.mk_complex] at h3
    have h4 : #(Algebra.adjoin F (Set.range ((↑) : b → ℂ))) ≤ ℵ₀ := Cardinal.mk_le_aleph0
    exact absurd (h3.trans (max_le h4 le_rfl)) (not_le.2 Cardinal.aleph0_lt_continuum)
  intro hc
  refine hunc (hc.mono fun i hi => ?_)
  let v : b → ℂ := (↑)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hb
  let e : Equiv.Perm b := Equiv.swap ⟨t, htm⟩ ⟨i, hi⟩
  let E : Algebra.adjoin F (Set.range v) ≃ₐ[F] Algebra.adjoin F (Set.range v) :=
    hb.1.aevalEquiv.symm.trans ((AlgEquiv.ofAlgHom (MvPolynomial.rename e)
      (MvPolynomial.rename e.symm) (by ext; simp) (by ext; simp)).trans hb.1.aevalEquiv)
  let α := IsAlgClosure.equivOfEquiv ℂ ℂ E.toRingEquiv
  have hα : ∀ s, α (algebraMap _ ℂ s) = algebraMap _ ℂ (E s) :=
    fun s => IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ E.toRingEquiv s
  refine ⟨(α : ℂ →+* ℂ), ?_, ?_⟩
  · ext a
    have := hα (algebraMap F _ a)
    have h2 : α (algebraMap F ℂ a) = algebraMap F ℂ a := by simpa using this
    exact h2
  · have := hα (hb.1.aevalEquiv (MvPolynomial.X ⟨t, htm⟩))
    simpa [E, e, v] using this

theorem exists_affine {X : SmallScheme₄} (x : Sp ℂ ⟶ X) : ∃ (U : X.Opens) (hU : IsAffineOpen U) (h : Γ(X, U) →+* ℂ),
    x = Spec.map (CommRingCat.ofHom h) ≫ hU.fromSpec := by
  obtain ⟨y⟩ : Nonempty (Sp ℂ) := inferInstance
  obtain ⟨U, hU, hm, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x y) (TopologicalSpace.Opens.mem_top _)
  have hle : ⊤ ≤ x ⁻¹ᵁ U := by
    intro z _
    have : z = y := Subsingleton.elim _ _
    subst this; exact hm
  refine ⟨U, hU, ((x.appLE U ⊤ hle) ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom, ?_⟩
  have := IsAffineOpen.SpecMap_appLE_fromSpec x hU (isAffineOpen_top _) hle
  simp only [CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc]
  rw [this]
  simp [IsAffineOpen.fromSpec_top]

theorem factor (φ₀ : F →+* ℂ) {X : SmallScheme₄} (x : Sp ℂ ⟶ X)
    (hc : {y : Sp ℂ ⟶ X | ∃ α : ℂ →+* ℂ, α.comp φ₀ = φ₀ ∧ y = spm α ≫ x}.Countable) :
    ∃ x₀ : Sp F ⟶ X, x = spm φ₀ ≫ x₀ := by
  obtain ⟨U, hU, h, rfl⟩ := exists_affine x
  have hfm : Mono hU.fromSpec := inferInstance
  have hin : ∀ a, h a ∈ φ₀.range := by
    intro a
    by_contra ha
    refine exists_embeddings φ₀ _ ha ?_
    choose! A hA using (fun z (hz : z ∈ ({z | ∃ α : ℂ →+* ℂ, α.comp φ₀ = φ₀ ∧ α (h a) = z} : Set ℂ)) => hz)
    have hm : Set.MapsTo (fun z => spm (A z) ≫ Spec.map (CommRingCat.ofHom h) ≫ hU.fromSpec)
        ({z | ∃ α : ℂ →+* ℂ, α.comp φ₀ = φ₀ ∧ α (h a) = z} : Set ℂ)
        {y | ∃ α : ℂ →+* ℂ, α.comp φ₀ = φ₀ ∧ y = spm α ≫ Spec.map (CommRingCat.ofHom h) ≫ hU.fromSpec} :=
      fun z hz => ⟨A z, (hA z hz).1, rfl⟩
    refine hm.countable_of_injOn ?_ hc
    intro z hz z' hz' he
    have h1 : Spec.map (CommRingCat.ofHom ((A z).comp h)) = Spec.map (CommRingCat.ofHom ((A z').comp h)) := by
      simp only [CommRingCat.ofHom_comp, Spec.map_comp]
      rw [← cancel_mono hU.fromSpec]
      simpa [spm] using he
    have h2 := congrArg (fun f => f.hom a) (Spec.map_injective h1)
    simp only [CommRingCat.hom_ofHom, RingHom.comp_apply] at h2
    rw [← (hA z hz).2, ← (hA z' hz').2, h2]
  choose H hH using hin
  let h₀ : Γ(X, U) →+* F :=
    { toFun := H
      map_one' := φ₀.injective (by rw [hH]; simp)
      map_mul' := fun a b => φ₀.injective (by rw [hH]; simp [hH])
      map_zero' := φ₀.injective (by rw [hH]; simp)
      map_add' := fun a b => φ₀.injective (by rw [hH]; simp [hH]) }
  have hc' : φ₀.comp h₀ = h := RingHom.ext hH
  refine ⟨Spec.map (CommRingCat.ofHom h₀) ≫ hU.fromSpec, ?_⟩
  rw [← hc']
  simp [spm, CommRingCat.ofHom_comp, Spec.map_comp]
end UniformisationClosure
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.Hf
def HasDvrLifts {X Y : SmallScheme₄} (f : X ⟶ Y) : Prop :=
  ∀ (S : ValuativeCommSq f), IsDiscreteValuationRing S.R → S.commSq.HasLift

theorem HasDvrLifts.bc {X Y X' Y' : SmallScheme₄} {f : X ⟶ Y} {f' : X' ⟶ Y'} {iX : X' ⟶ X} {iY : Y' ⟶ Y}
    (hP : IsPullback iX f' f iY) (H : HasDvrLifts f) : HasDvrLifts f' := by
  intro S hS
  let S' : ValuativeCommSq f :=
    { R := S.R
      K := S.K
      i₁ := S.i₁ ≫ iX
      i₂ := S.i₂ ≫ iY
      commSq := ⟨by simp only [Category.assoc, hP.w, reassoc_of% S.commSq.w]⟩ }
  obtain ⟨l₀, hl₁, hl₂⟩ := (H S' hS).exists_lift
  refine ⟨⟨⟨hP.lift l₀ S.i₂ (by simpa [S'] using hl₂), ?_, hP.lift_snd _ _ _⟩⟩⟩
  apply hP.hom_ext
  · simpa [S'] using hl₁
  · simp only [Category.assoc]
    rw [hP.lift_snd, S.commSq.w]

theorem exists_discreteValuationRing {C L : Type} [CommRing C] [IsNoetherianRing C] [Field L] (q t : Ideal C) [q.IsPrime] [t.IsPrime]
    (hq : q ≤ t) (hne : q ≠ t) (ψ : FractionRing (C ⧸ q) →+* L) (hψ : ψ.Finite) :
    ∃ (V : ValuationSubring L) (φ : C →+* V), IsDiscreteValuationRing V ∧
      ψ.comp ((algebraMap (C ⧸ q) _).comp (Ideal.Quotient.mk q)) = (algebraMap V L).comp φ ∧
      (maximalIdeal V).comap φ = t := by
  let m : Ideal (C ⧸ q) := t.map (Ideal.Quotient.mk q)
  haveI : m.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hq
  have hm : m.comap (Ideal.Quotient.mk q) = t := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr hq]
  let A := Localization.AtPrime m
  let K₀ := FractionRing (C ⧸ q)
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing m.primeCompl A inferInstance
  have hmA : (maximalIdeal A).comap (algebraMap (C ⧸ q) A) = m := Localization.AtPrime.under_maximalIdeal
  have hnf : ¬ IsField A := by
    intro hF
    apply hne
    rw [(IsLocalRing.isField_iff_maximalIdeal_eq).mp hF, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp
        (IsLocalization.injective A (Ideal.primeCompl_le_nonZeroDivisors m))] at hmA
    rw [← hm, ← hmA, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  obtain ⟨W, hW, hW1, hW2⟩ := IsLocalRing.exists_valuationSubring_isDiscreteValuationRing_dominates hnf K₀
  letI : Algebra K₀ L := ψ.toAlgebra
  haveI : Module.Finite K₀ L := hψ
  obtain ⟨V, hV, hV1, hV2⟩ := ValuationSubring.exists_isDiscreteValuationRing_dominates_of_finiteDimensional
    (E := L) W hW
  let jV : A →+* V := (ψ.comp (algebraMap A K₀)).codRestrict V fun a => hV1 _ (hW1 a)
  refine ⟨V, jV.comp ((algebraMap (C ⧸ q) A).comp (Ideal.Quotient.mk q)), hV, ?_, ?_⟩
  · ext c
    show ψ (algebraMap (C ⧸ q) K₀ (Ideal.Quotient.mk q c)) =
      ψ (algebraMap A K₀ (algebraMap (C ⧸ q) A (Ideal.Quotient.mk q c)))
    rw [← IsScalarTower.algebraMap_apply]
  · have h1 : Ideal.comap jV (maximalIdeal V) = maximalIdeal A := by
      symm
      refine (maximalIdeal.isMaximal A).eq_of_le (Ideal.IsPrime.comap _).ne_top fun a ha => ?_
      rw [Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff]
      exact hV2 ⟨_, hW1 a⟩ (ValuationSubring.coe_mem_nonunits_iff.1 ((hW2 a).1 ha))
    rw [← Ideal.comap_comap, ← Ideal.comap_comap, h1, hmA, hm]

theorem specializingMap_of_dvr {C : Type} [CommRing C] [IsNoetherianRing C] {X : SmallScheme₄} (g : X ⟶ Sp C) [LocallyOfFiniteType g]
    (H : HasDvrLifts g) : SpecializingMap g := by
  intro x t hxt
  by_cases hne : g x = t
  · exact ⟨x, specializes_rfl, hne⟩
  let q : Ideal C := (g x).asIdeal
  haveI : q.IsPrime := (g x).isPrime
  haveI := t.isPrime
  have hq : q ≤ t.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hxt
  let K₀ := FractionRing (C ⧸ q)
  let iK : C →+* K₀ := (algebraMap (C ⧸ q) K₀).comp (Ideal.Quotient.mk q)
  have hiK : RingHom.ker iK = q := by
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective (C ⧸ q) K₀),
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  let XK := pullback g (spm iK)
  haveI : JacobsonSpace XK := LocallyOfFiniteType.jacobsonSpace (pullback.snd g (spm iK))
  let pt : Sp K₀ := closedPoint K₀
  have hpt : g x = (spm iK) pt := by
    apply PrimeSpectrum.ext
    rw [Spec.map_apply]
    show q = Ideal.comap iK (maximalIdeal K₀)
    rw [(IsLocalRing.isField_iff_maximalIdeal_eq).mp (Field.toIsField K₀), ← RingHom.ker_eq_comap_bot, hiK]
  obtain ⟨x', hx'1, -⟩ := Scheme.Pullback.exists_preimage_pullback x pt hpt
  obtain ⟨z', hz'cl, hz'c⟩ := nonempty_inter_closedPoints (Z := closure {x'}) ⟨x', subset_closure rfl⟩
    isClosed_closure.isLocallyClosed
  rw [mem_closedPoints_iff] at hz'c
  have hxz : x ⤳ (pullback.fst g (spm iK)) z' := by
    rw [← hx'1]
    exact (specializes_iff_mem_closure.mpr hz'cl).map (pullback.fst g _).continuous
  let L : Type := XK.residueField z'
  let ψ : CommRingCat.of K₀ ⟶ XK.residueField z' :=
    Spec.preimage (XK.fromSpecResidueField z' ≫ pullback.snd g (spm iK))
  have hψ : Spec.map ψ = XK.fromSpecResidueField z' ≫ pullback.snd g _ := Spec.map_preimage _
  haveI : IsClosedImmersion (XK.fromSpecResidueField z') := isClosed_singleton_iff_isClosedImmersion.mp hz'c
  have hfinψ : ψ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, hψ]
    exact (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace).mpr inferInstance
  obtain ⟨V, φC, hV, hcomm, hmax⟩ := exists_discreteValuationRing (L := L) q t.asIdeal hq (fun e => hne (PrimeSpectrum.ext e)) ψ.hom hfinψ
  have w : (XK.fromSpecResidueField z' ≫ pullback.fst g (spm iK)) ≫ g = spm (algebraMap V L) ≫ spm φC := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← hψ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext1
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    exact hcomm
  obtain ⟨l, hl₁, hl₂⟩ := (H (ValuativeCommSq.mk (R := V) (K := L) _ (spm φC) ⟨w⟩) hV).exists_lift
  dsimp only at hl₁ hl₂
  refine ⟨l (closedPoint V), hxz.trans ?_, ?_⟩
  · have h1 : (pullback.fst g (spm iK)) z' = l (spm (algebraMap V L) (closedPoint L)) := by
      rw [← Scheme.Hom.comp_apply, hl₁, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    rw [h1]
    exact (specializes_closedPoint _).map l.continuous
  · rw [← Scheme.Hom.comp_apply, hl₂]
    apply PrimeSpectrum.ext
    rw [Spec.map_apply]
    exact hmax

theorem universallyClosed_of_hasDvrLifts {C : Type} [CommRing C] [IsNoetherianRing C] {X : SmallScheme₄} (g : X ⟶ Sp C) [LocallyOfFiniteType g]
    [QuasiCompact g] (H : HasDvrLifts g) : UniversallyClosed g := by
  apply AlgebraicGeometry.universallyClosed_of_forall_finite_isClosedMap_pullback_snd_mvPolynomial g
  intro ι _
  exact (isClosedMap_iff_specializingMap _).2 (specializingMap_of_dvr _ (H.bc (IsPullback.of_hasPullback _ _)))
end UnitaryShimuraModels.Hf
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.Hf
theorem ex_aff {Y : SmallScheme₄} (y : Y) (U : Y.Opens) (h : y ∈ U) : ∃ (T : Type) (_ : CommRing T) (w : Sp T ⟶ Y),
    IsOpenImmersion w ∧ y ∈ Set.range w ∧ Set.range w ⊆ U := by
  obtain ⟨T, w, h1, h2, h3⟩ := Scheme.exists_affine_mem_range_and_range_subset h
  exact ⟨T, inferInstance, w, h1, h2, h3⟩
theorem exists_ringHom_spm_eq {T T' : Type} [CommRing T] [CommRing T'] (w : Sp T' ⟶ Sp T) : ∃ φ : T →+* T', spm φ = w :=
  ⟨(Spec.preimage w).hom, Spec.map_preimage w⟩
theorem noeth_of {T : Type} [CommRing T] {Y : SmallScheme₄} [IsLocallyNoetherian Y] (w : Sp T ⟶ Y) [IsOpenImmersion w] :
    IsNoetherianRing T := by
  have : IsLocallyNoetherian (Sp T) := isLocallyNoetherian_of_isOpenImmersion w
  exact isLocallyNoetherian_Spec.1 this
theorem red_of {T : Type} [CommRing T] {Y : SmallScheme₄} [IsReduced Y] (w : Sp T ⟶ Y) [IsOpenImmersion w] :
    _root_.IsReduced T := by
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  exact (affine_isReduced_iff _).1 this
theorem mem_asIdeal_spm_iff_map_eq_zero {T Ω : Type} [CommRing T] [Field Ω] (φ : T →+* Ω) (p : Sp Ω) (t : T) :
    t ∈ (spm φ p).asIdeal ↔ φ t = 0 := by
  rw [Spec.map_apply]
  show φ t ∈ p.asIdeal ↔ _
  rw [Subsingleton.elim p (⊥ : PrimeSpectrum Ω)]
  exact Ideal.mem_bot
theorem fam_of_dense {Y : SmallScheme₄} [IsReduced Y] {ι : Type} (Ω : ι → Type) [∀ a, Field (Ω a)] (z : ∀ a, Sp (Ω a) ⟶ Y)
    (hd : Dense (⋃ a, Set.range (z a))) {T : Type} [CommRing T] (w : Sp T ⟶ Y) [IsOpenImmersion w] :
    ∃ (J : Set ι) (φ : ∀ b : J, T →+* Ω b), (∀ b, spm (φ b) ≫ w = z b) ∧ ∀ t, (∀ b, φ b t = 0) → t = 0 := by
  have := red_of w
  let J : Set ι := {a | Set.range (z a) ⊆ Set.range w}
  choose φ hφ using fun b : J => exists_ringHom_spm_eq (IsOpenImmersion.lift w (z b) b.2)
  have h1 : ∀ b, spm (φ b) ≫ w = z b := fun b => by rw [hφ, IsOpenImmersion.lift_fac]
  refine ⟨J, φ, h1, fun t ht => ?_⟩
  by_contra h0
  have hne : (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum T)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    exact h0 (PrimeSpectrum.basicOpen_eq_bot_iff t |>.1 (SetLike.coe_injective h)).eq_zero
  obtain ⟨_, ⟨q, hq, rfl⟩, hy⟩ := hd.inter_open_nonempty _
    (w.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen t).2) (hne.image w)
  obtain ⟨a, p, hp⟩ := Set.mem_iUnion.1 hy
  have ha : a ∈ J := by
    rintro _ ⟨p', rfl⟩
    rw [Subsingleton.elim p' p, hp]; exact ⟨q, rfl⟩
  have : spm (φ ⟨a, ha⟩) p = q := w.isOpenEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, h1, hp])
  apply hq
  rw [← this]
  exact (mem_asIdeal_spm_iff_map_eq_zero _ _ _).2 (ht _)

theorem sect {P X : SmallScheme₄} (π : P ⟶ X) [IsProper π] [IsReduced X] [IsLocallyNoetherian X]
    (R : ∀ (T : Type) [CommRing T], (Sp T ⟶ P) → Prop)
    (bc : ∀ (T T' : Type) [CommRing T] [CommRing T'] [IsNoetherianRing T] [IsNoetherianRing T'] (φ : T →+* T') z,
      R T z → R T' (spm φ ≫ z))
    (fn : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] z z', R T z → R T z' → z ≫ π = z' ≫ π → z = z')
    {ι : Type} [Finite ι] (Ω : ι → Type) [∀ a, Field (Ω a)] (z : ∀ a, Sp (Ω a) ⟶ P)
    (hd : Dense (⋃ a, Set.range (z a ≫ π)))
    (loc : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (w : Sp T ⟶ P) (J : Set ι) (φ : ∀ b : J, T →+* Ω b),
      (∀ b, spm (φ b) ≫ w = z b) → (∀ t, (∀ b, φ b t = 0) → t = 0) → R T w) :
    ∃ σ : X ⟶ P, σ ≫ π = 𝟙 X ∧ (∀ a, z a ≫ π ≫ σ = z a) ∧
      ∀ (k : Type) [Field k] (x : Sp k ⟶ X), R k (x ≫ σ) := by
  let g : ι → SmallScheme₄ := fun a => Sp (Ω a)
  let d : (∐ g : SmallScheme₄) ⟶ P := Sigma.desc z
  have hs : ∀ b : (∐ g : SmallScheme₄), ∃ a p, Sigma.ι g a p = b := fun b => (sigmaOpenCover g).exists_eq b
  haveI : Finite (∐ g : SmallScheme₄) := Finite.of_surjective (fun x : (Σ a, g a) => Sigma.ι g x.1 x.2)
    fun b => by obtain ⟨a, p, h⟩ := hs b; exact ⟨⟨a, p⟩, h⟩
  haveI : QuasiCompact d := ⟨fun U _ _ => (Set.toFinite _).isCompact⟩
  haveI : IsReduced (∐ g : SmallScheme₄) := by
    haveI : ∀ a, IsReduced ((sigmaOpenCover g).X a) := fun a => inferInstanceAs (IsReduced (Sp (Ω a)))
    exact IsReduced.of_openCover _ (sigmaOpenCover g)
  haveI : IsSchemeTheoreticallyDominant d.toImage := by
    rw [isSchemeTheoreticallyDominant_iff]
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun U : P.affineOpens => ⟨d.imageι ⁻¹ᵁ U, U.2.preimage _⟩) ?_ fun U => ?_
    · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
    · rw [Scheme.Hom.ker_apply]
      exact (RingHom.injective_iff_ker_eq_bot _).1 (d.toImage_app_injective U)
  haveI : IsReduced d.image := IsSchemeTheoreticallyDominant.isReduced d.toImage
  let z' : ∀ a, Sp (Ω a) ⟶ d.image := fun a => Sigma.ι g a ≫ d.toImage
  have hz' : ∀ a, z' a ≫ d.imageι = z a := fun a => by simp [z', d]
  have hd' : Dense (⋃ a, Set.range (z' a)) := d.toImage.denseRange.mono (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, p, rfl⟩ := hs b
    exact Set.mem_iUnion.2 ⟨a, p, Scheme.Hom.comp_apply _ _ _⟩)
  let c := d.imageι ≫ π
  haveI : IsLocallyNoetherian d.image := LocallyOfFiniteType.isLocallyNoetherian c
  have hR : ∀ (T : Type) [CommRing T] (w : Sp T ⟶ d.image) [IsOpenImmersion w], R T (w ≫ d.imageι) := by
    intro T _ w _
    have := noeth_of w
    obtain ⟨J, φ, h1, h2⟩ := fam_of_dense Ω z' hd' w
    exact loc T _ J φ (fun b => by rw [reassoc_of% (h1 b), hz']) h2
  have hR' : ∀ (T₀ T : Type) [CommRing T₀] [CommRing T] [IsNoetherianRing T] (w₀ : Sp T₀ ⟶ d.image)
      [IsOpenImmersion w₀] (w : Sp T ⟶ d.image), Set.range w ⊆ Set.range w₀ → R T (w ≫ d.imageι) := by
    intro T₀ T _ _ _ w₀ _ w h
    have := noeth_of w₀
    obtain ⟨φ, hφ⟩ := exists_ringHom_spm_eq (IsOpenImmersion.lift w₀ w h)
    have := bc T₀ T φ _ (hR T₀ w₀)
    rwa [hφ, IsOpenImmersion.lift_fac_assoc] at this
  haveI : Mono c := by
    have : pullback.fst c c = pullback.snd c c := by
      haveI : IsLocallyNoetherian (pullback c c) := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst c c)
      refine Scheme.hom_ext_of_forall _ _ fun q => ?_
      obtain ⟨T₁, _, w₁, _, h₁, -⟩ := ex_aff (pullback.fst c c q) ⊤ trivial
      obtain ⟨T₂, _, w₂, _, h₂, -⟩ := ex_aff (pullback.snd c c q) ⊤ trivial
      obtain ⟨T, _, w, _, h, h'⟩ := ex_aff q
        (pullback.fst c c ⁻¹ᵁ w₁.opensRange ⊓ pullback.snd c c ⁻¹ᵁ w₂.opensRange) ⟨h₁, h₂⟩
      have := noeth_of w
      refine ⟨w.opensRange, h, ?_⟩
      have e : w ≫ pullback.fst c c = w ≫ pullback.snd c c := by
        rw [← cancel_mono d.imageι]
        refine fn T _ _ (hR' T₁ T w₁ _ ?_) (hR' T₂ T w₂ _ ?_) ?_
        · rintro _ ⟨p, rfl⟩; rw [Scheme.Hom.comp_apply]; exact (h' ⟨p, rfl⟩).1
        · rintro _ ⟨p, rfl⟩; rw [Scheme.Hom.comp_apply]; exact (h' ⟨p, rfl⟩).2
        · simp only [Category.assoc]; rw [pullback.condition (f := c) (g := c)]
      rw [← w.isoOpensRange_inv_comp, Category.assoc, Category.assoc, e]
    exact ⟨fun a b h => by
      rw [← pullback.lift_fst a b h, this, pullback.lift_snd]⟩
  haveI : IsClosedImmersion c := (IsClosedImmersion.iff_isProper_and_mono c).2 ⟨inferInstance, inferInstance⟩
  haveI : IsDominant c := ⟨hd.mono (by
    intro y hy
    obtain ⟨a, p, rfl⟩ := Set.mem_iUnion.1 hy
    exact ⟨z' a p, by rw [← Scheme.Hom.comp_apply, reassoc_of% (hz' a)]⟩)⟩
  haveI : IsIso c := isIso_of_isClosedImmersion_of_surjective c
  refine ⟨inv c ≫ d.imageι, by rw [Category.assoc]; exact IsIso.inv_hom_id c, fun a => ?_, fun k _ x => ?_⟩
  · rw [← hz' a, Category.assoc, ← Category.assoc d.imageι, IsIso.hom_inv_id_assoc]
  · obtain ⟨T₁, _, w₁, _, h₁, -⟩ := ex_aff ((x ≫ inv c) (closedPoint k)) ⊤ trivial
    rw [← Category.assoc]
    refine hR' T₁ k w₁ _ ?_
    rintro _ ⟨p, rfl⟩
    rwa [Subsingleton.elim p (closedPoint k)]
theorem dense_of_inj {T ι : Type} [CommRing T] [Finite ι] (Ω : ι → Type) [∀ a, Field (Ω a)] (φ : ∀ a, T →+* Ω a)
    (h : ∀ t, (∀ b, φ b t = 0) → t = 0) : Dense (⋃ a, Set.range (spm (φ a))) := by
  refine (PrimeSpectrum.isBasis_basic_opens (R := T)).dense_iff.2 ?_
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨q, hq⟩
  have : ¬ ∀ b, φ b t = 0 := fun H => hq (by rw [h t H]; exact q.asIdeal.zero_mem)
  obtain ⟨b, hb⟩ := not_forall.1 this
  exact ⟨spm (φ b) (closedPoint _), fun H => hb ((mem_asIdeal_spm_iff_map_eq_zero _ _ _).1 H), Set.mem_iUnion.2 ⟨b, _, rfl⟩⟩
theorem red_of_inj {T ι : Type} [CommRing T] (Ω : ι → Type) [∀ a, Field (Ω a)] (φ : ∀ a, T →+* Ω a)
    (h : ∀ t, (∀ b, φ b t = 0) → t = 0) : _root_.IsReduced T :=
  ⟨fun t ht => h t fun b => (ht.map (φ b)).eq_zero⟩
theorem ext_fam {T ι : Type} [CommRing T] [Finite ι] (Ω : ι → Type) [∀ a, Field (Ω a)] (φ : ∀ a, T →+* Ω a)
    (h : ∀ t, (∀ b, φ b t = 0) → t = 0) {W Y : SmallScheme₄} (f : W ⟶ Sp T) [Flat f] (s : Y ⟶ Sp T) [IsSeparated s]
    (a b : W ⟶ Y) (hs : a ≫ s = b ≫ s)
    (H : ∀ c (Z : SmallScheme₄) (w : Z ⟶ W) (t : Z ⟶ Sp (Ω c)), w ≫ f = t ≫ spm (φ c) → w ≫ a = w ≫ b) : a = b := by
  have := red_of_inj Ω φ h
  let g : ι → SmallScheme₄ := fun a => Sp (Ω a)
  let d : (∐ g : SmallScheme₄) ⟶ Sp T := Sigma.desc fun a => spm (φ a)
  haveI : IsDominant d := ⟨(dense_of_inj Ω φ h).mono (by
    intro y hy
    obtain ⟨a, p, rfl⟩ := Set.mem_iUnion.1 hy
    exact ⟨Sigma.ι g a p, by rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]⟩)⟩
  haveI := IsSchemeTheoreticallyDominant.of_isDominant d
  refine AbelianSchemeRigidity.ext_of_std a b s hs (pullback.fst f d) ?_
  refine Scheme.Cover.hom_ext ((sigmaOpenCover g).pullback₁ (pullback.snd f d)) _ _ fun c => ?_
  rw [← Category.assoc, ← Category.assoc]
  refine H c _ _ (pullback.snd (pullback.snd f d) (Sigma.ι g c)) ?_
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  erw [pullback.condition (f := pullback.snd f d) (g := Sigma.ι g c)]
  exact (Category.assoc _ _ _).trans (congrArg _ (Sigma.ι_desc _ _))
end UnitaryShimuraModels.Hf
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.Md
theorem specMap_ringHom_comp₂ {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] (φ : R →+* S) (ψ : S →+* S') :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
theorem specMap_ringHom_id₆ (R : Type) [CommRing R] : spm (RingHom.id R) = 𝟙 _ := by simp
theorem exists_specMap_eq {R S : Type} [CommRing R] [CommRing S] (s : Sp S ⟶ Sp R) : ∃ φ : R →+* S, spm φ = s :=
  ⟨(Spec.preimage s).hom, Spec.map_preimage s⟩
theorem eq_of_specMap_eq₄ {R S : Type} [CommRing R] [CommRing S] {φ ψ : R →+* S} (h : spm φ = spm ψ) : φ = ψ :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

structure Fn (S : SmallScheme₄) : Type 1 where
  obj : ∀ {T : Type} [CommRing T], (Sp T ⟶ S) → Type
  map : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') {x : Sp T ⟶ S} {x' : Sp T' ⟶ S},
    spm ψ ≫ x = x' → obj x → obj x'
  map_id : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ S} (h) (a : obj x), map (RingHom.id T) h a = a
  map_comp : ∀ {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] (ψ : T →+* T') (ψ' : T' →+* T'')
    {x : Sp T ⟶ S} {x' : Sp T' ⟶ S} {x'' : Sp T'' ⟶ S} (h : spm ψ ≫ x = x') (h' : spm ψ' ≫ x' = x'')
    (h'' : spm (ψ'.comp ψ) ≫ x = x'') (a : obj x), map ψ' h' (map ψ h a) = map (ψ'.comp ψ) h'' a
variable {S S' : SmallScheme₄}
structure Rep (G : Fn S) {Z : SmallScheme₄} (ζ : Z ⟶ S) where
  pt : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ S}, G.obj x → (Sp T ⟶ Z)
  ovr : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ S} (a : G.obj x), pt a ≫ ζ = x
  nat : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') {x : Sp T ⟶ S} {x' : Sp T' ⟶ S}
    (h : spm ψ ≫ x = x') (a : G.obj x), pt (G.map ψ h a) = spm ψ ≫ pt a
  inj : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ S} (a a' : G.obj x), pt a = pt a' → a = a'
  surj : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ S} (z : Sp T ⟶ Z), z ≫ ζ = x → ∃ a : G.obj x, pt a = z
def FinRep (G : Fn S) : Prop := ∃ (Z : SmallScheme₄) (ζ : Z ⟶ S), IsFinite ζ ∧ Nonempty (Rep G ζ)
def Fn.loc (G : Fn S) (m : S' ⟶ S) : Fn S' where
  obj x := G.obj (x ≫ m)
  map ψ _ _ h a := G.map ψ (by rw [← h, Category.assoc]) a
  map_id _ a := G.map_id _ a
  map_comp ψ ψ' _ _ _ _ _ _ a := G.map_comp ψ ψ' _ _ _ a
theorem Fn.map_congr (G : Fn S) {T T' : Type} [CommRing T] [CommRing T'] {ψ ψ' : T →+* T'} (e : ψ = ψ')
    {x : Sp T ⟶ S} {x' : Sp T' ⟶ S} (h h') (a : G.obj x) : G.map ψ (x' := x') h a = G.map ψ' h' a := by
  subst e; rfl
def Rep.loc {G : Fn S} {Z : SmallScheme₄} {ζ : Z ⟶ S} (r : Rep G ζ) (m : S' ⟶ S) : Rep (G.loc m) (pullback.snd ζ m) where
  pt {_ _ x} a := pullback.lift (r.pt a) x (r.ovr a)
  ovr a := pullback.lift_snd _ _ _
  nat ψ _ _ h a := by
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.assoc]; exact r.nat ψ _ a
    · simp only [pullback.lift_snd, Category.assoc, h]
  inj a a' h := r.inj _ _ (by simpa only [pullback.lift_fst] using congrArg (· ≫ pullback.fst ζ m) h)
  surj {_ _ x} z h := by
    obtain ⟨a, ha⟩ := r.surj (x := x ≫ m) (z ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, ← h, Category.assoc])
    refine ⟨a, ?_⟩
    apply pullback.hom_ext
    · simpa only [pullback.lift_fst] using ha
    · simp only [pullback.lift_snd, h]
theorem FinRep.loc {G : Fn S} (h : FinRep G) (m : S' ⟶ S) : FinRep (G.loc m) := by
  obtain ⟨Z, ζ, hf, ⟨r⟩⟩ := h
  exact ⟨_, _, inferInstance, ⟨r.loc m⟩⟩
theorem FinRep.closed {R : Type} [CommRing R] {G G' : Fn (Sp R)} (hG : FinRep G)
    (η : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ Sp R}, G'.obj x → G.obj x)
    (nat : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') {x : Sp T ⟶ Sp R} {x' : Sp T' ⟶ Sp R}
      (h : spm ψ ≫ x = x') (a : G'.obj x), η (G'.map ψ h a) = G.map ψ h (η a))
    (inj : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ Sp R} (a a' : G'.obj x), η a = η a' → a = a')
    (cl : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ Sp R} (a : G.obj x), ∃ J : Ideal T,
      ∀ {T' : Type} [CommRing T'] (ψ : T →+* T') {x' : Sp T' ⟶ Sp R} (h : spm ψ ≫ x = x'),
        (∃ b, η b = G.map ψ h a) ↔ J ≤ RingHom.ker ψ) : FinRep G' := by
  obtain ⟨Z, ζ, hf, ⟨r⟩⟩ := hG
  haveI : IsAffine Z := isAffine_of_isAffineHom ζ
  let B : Type := Γ(Z, ⊤)
  let e : Sp B ≅ Z := Z.isoSpec.symm
  obtain ⟨ξ, hξ⟩ := r.surj e.hom rfl
  obtain ⟨J, hJ⟩ := cl ξ
  let j : Sp (B ⧸ J) ⟶ Z := spm (Ideal.Quotient.mk J) ≫ e.hom
  haveI : IsClosedImmersion (spm (Ideal.Quotient.mk J)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  haveI : IsClosedImmersion j := inferInstance
  have key : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ Sp R} (b : G'.obj x), ∃ z, z ≫ j = r.pt (η b) := by
    intro T _ x b
    obtain ⟨β, hβ⟩ := exists_specMap_eq (r.pt (η b) ≫ e.inv)
    have h1 : spm β ≫ e.hom = r.pt (η b) := by rw [hβ]; simp
    have h : spm β ≫ e.hom ≫ ζ = x := by rw [← Category.assoc, h1, r.ovr]
    have h2 := (hJ β h).1 ⟨b, r.inj _ _ (by rw [r.nat, hξ, h1])⟩
    refine ⟨spm (Ideal.Quotient.lift J β fun a ha => h2 ha), ?_⟩
    rw [← h1, ← Category.assoc, ← specMap_ringHom_comp₂]; rfl
  choose z hz using @key
  refine ⟨_, j ≫ ζ, inferInstance, ⟨⟨fun a => z a, fun a => ?_, fun ψ _ _ h a => ?_, fun a a' h => ?_, fun {T _ x} w h => ?_⟩⟩⟩
  · rw [← Category.assoc, hz, r.ovr]
  · rw [← cancel_mono j, hz, Category.assoc, hz, nat, r.nat]
  · exact inj _ _ (r.inj _ _ (by rw [← hz, ← hz, h]))
  · obtain ⟨β, rfl⟩ := exists_specMap_eq w
    have h' : spm (β.comp (Ideal.Quotient.mk J)) ≫ e.hom ≫ ζ = x := by
      rw [← h, specMap_ringHom_comp₂]; simp only [j, Category.assoc]
    obtain ⟨b, hb⟩ := (hJ _ h').2 fun a ha => by
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    refine ⟨b, ?_⟩
    rw [← cancel_mono j, hz, hb, r.nat, hξ, specMap_ringHom_comp₂]; simp only [j, Category.assoc]
def Fn.prod (G G' : Fn S) : Fn S where
  obj x := G.obj x × G'.obj x
  map ψ _ _ h a := (G.map ψ h a.1, G'.map ψ h a.2)
  map_id _ a := by rw [G.map_id, G'.map_id]
  map_comp ψ ψ' _ _ _ _ _ h a := by rw [G.map_comp _ _ _ _ h, G'.map_comp _ _ _ _ h]
def Fn.pow (G : Fn S) (n : ℕ) : Fn S where
  obj x := Fin n → G.obj x
  map ψ _ _ h a := fun j => G.map ψ h (a j)
  map_id _ a := funext fun _ => G.map_id _ _
  map_comp ψ ψ' _ _ _ _ _ h a := funext fun _ => G.map_comp _ _ _ _ h _
theorem FinRep.prod {G G' : Fn S} (h : FinRep G) (h' : FinRep G') : FinRep (G.prod G') := by
  obtain ⟨Z, ζ, hf, ⟨r⟩⟩ := h
  obtain ⟨Z', ζ', hf', ⟨r'⟩⟩ := h'
  refine ⟨_, pullback.fst ζ ζ' ≫ ζ, inferInstance, ⟨⟨fun a => pullback.lift (r.pt a.1) (r'.pt a.2)
    (by rw [r.ovr, r'.ovr]), fun a => ?_, fun ψ _ _ h a => ?_, fun a a' h => ?_, fun {T _ x} w h => ?_⟩⟩⟩
  · rw [pullback.lift_fst_assoc, r.ovr]
  · apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.assoc]; exact r.nat ψ _ _
    · simp only [pullback.lift_snd, Category.assoc]; exact r'.nat ψ _ _
  · exact Prod.ext (r.inj _ _ (by simpa only [pullback.lift_fst] using congrArg (· ≫ pullback.fst ζ ζ') h))
      (r'.inj _ _ (by simpa only [pullback.lift_snd] using congrArg (· ≫ pullback.snd ζ ζ') h))
  · obtain ⟨a, ha⟩ := r.surj (x := x) (w ≫ pullback.fst _ _) (by rw [Category.assoc, h])
    obtain ⟨a', ha'⟩ := r'.surj (x := x) (w ≫ pullback.snd _ _)
      (by rw [Category.assoc, ← pullback.condition, h])
    refine ⟨(a, a'), ?_⟩
    apply pullback.hom_ext
    · simpa only [pullback.lift_fst] using ha
    · simpa only [pullback.lift_snd] using ha'
theorem FinRep.pow {R : Type} [CommRing R] {G : Fn (Sp R)} (h : FinRep G) : ∀ n, FinRep (G.pow n)
  | 0 => ⟨_, 𝟙 _, inferInstance, ⟨⟨fun {_ _ x} _ => x, fun _ => Category.comp_id _, fun _ _ _ h _ => h.symm,
      fun _ _ _ => funext fun j => j.elim0, fun z h => ⟨fun j => j.elim0, by rw [← h]; simp⟩⟩⟩⟩
  | n + 1 => (h.prod (h.pow n)).closed (G' := G.pow (n + 1)) (fun a => (a 0, fun j => a j.succ))
      (fun _ _ _ _ _ => rfl)
      (fun a a' e => funext fun j => Fin.cases (congrArg Prod.fst e)
        (fun j => congrFun (congrArg Prod.snd e) j) j)
      (fun a => ⟨⊥, fun ψ _ h => ⟨fun _ => bot_le, fun _ =>
        ⟨Fin.cons (G.map ψ h a.1) fun j => G.map ψ h (a.2 j), rfl⟩⟩⟩)
end UnitaryShimuraModels.Md
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.Md
variable {S : SmallScheme₄}
structure AffineRepresentabilityData (G : Fn S) {T : Type} [CommRing T] (x : Sp T ⟶ S) where
  B : Type
  [cr : CommRing B]
  ζ : Sp B ⟶ Sp T
  fin : IsFinite ζ
  cl : ∀ {T' : Type} [CommRing T'] (s : Sp T' ⟶ Sp T) {y : Sp T' ⟶ S}, s ≫ x = y → G.obj y → (Sp T' ⟶ Sp B)
  ovr : ∀ {T' : Type} [CommRing T'] (s : Sp T' ⟶ Sp T) {y : Sp T' ⟶ S} (h : s ≫ x = y) (a : G.obj y),
    cl s h a ≫ ζ = s
  nat : ∀ {T' T'' : Type} [CommRing T'] [CommRing T''] (ψ : T' →+* T'') (s : Sp T' ⟶ Sp T) (s' : Sp T'' ⟶ Sp T)
    {y : Sp T' ⟶ S} {y' : Sp T'' ⟶ S} (h : s ≫ x = y) (h' : s' ≫ x = y') (hy : spm ψ ≫ y = y') (a : G.obj y),
    spm ψ ≫ s = s' → cl s' h' (G.map ψ hy a) = spm ψ ≫ cl s h a
  inj : ∀ {T' : Type} [CommRing T'] (s : Sp T' ⟶ Sp T) {y : Sp T' ⟶ S} (h : s ≫ x = y) (a a' : G.obj y),
    cl s h a = cl s h a' → a = a'
  surj : ∀ {T' : Type} [CommRing T'] (s : Sp T' ⟶ Sp T) {y : Sp T' ⟶ S} (h : s ≫ x = y) (z : Sp T' ⟶ Sp B),
    z ≫ ζ = s → ∃ a : G.obj y, cl s h a = z
attribute [instance] AffineRepresentabilityData.cr
theorem AffineRepresentabilityData.ex {G : Fn S} {T : Type} [CommRing T] {x : Sp T ⟶ S} (h : FinRep (G.loc x)) : Nonempty (AffineRepresentabilityData G x) := by
  obtain ⟨Z, ζ, hf, ⟨r⟩⟩ := h
  have : IsAffine Z := isAffine_of_isAffineHom ζ
  let B : Type := Γ(Z, ⊤)
  let e : Sp B ≅ Z := Z.isoSpec.symm
  refine ⟨⟨B, e.hom ≫ ζ, inferInstance, fun s _ h a => r.pt (x := s) (show G.obj (s ≫ x) from h ▸ a) ≫ e.inv, ?_, ?_, ?_, ?_⟩⟩
  · rintro T' _ s _ rfl a
    simp only [Category.assoc, e.inv_hom_id_assoc]; exact r.ovr _
  · rintro T' T'' _ _ ψ s s' _ _ rfl rfl hy a hs
    rw [← Category.assoc, ← r.nat ψ hs]; rfl
  · rintro T' _ s _ rfl a a' h
    exact r.inj _ _ ((cancel_mono _).1 h)
  · rintro T' _ s _ rfl z h
    obtain ⟨a, ha⟩ := r.surj (x := s) (z ≫ e.hom) (by rw [Category.assoc, h])
    exact ⟨a, by simp only [ha, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
theorem isPullback_aff {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {p : Sp A ⟶ Sp B} {q : Sp A ⟶ Sp C} {f : Sp B ⟶ Sp D} {g : Sp C ⟶ Sp D} (w : p ≫ f = q ≫ g)
    (H : ∀ (T : Type) [CommRing T] (b : Sp T ⟶ Sp B) (c : Sp T ⟶ Sp C), b ≫ f = c ≫ g →
      ∃! a : Sp T ⟶ Sp A, a ≫ p = b ∧ a ≫ q = c) : IsPullback p q f g := by
  let E : Type := Γ(pullback f g, ⊤)
  let e : Sp E ≅ pullback f g := (pullback f g).isoSpec.symm
  obtain ⟨k, ⟨h1, h2⟩, -⟩ := H E (e.hom ≫ pullback.fst _ _) (e.hom ≫ pullback.snd _ _)
    (by simp only [Category.assoc, pullback.condition])
  refine IsPullback.of_iso_pullback ⟨w⟩ ⟨pullback.lift p q w, e.inv ≫ k, ?_, ?_⟩ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)
  · refine (H A p q w).unique ⟨?_, ?_⟩ ⟨Category.id_comp _, Category.id_comp _⟩ <;>
      simp only [Category.assoc, h1, h2, e.inv_hom_id_assoc, pullback.lift_fst, pullback.lift_snd]
  · apply pullback.hom_ext <;>
      simp only [Category.assoc, h1, h2, e.inv_hom_id_assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
namespace AffineRepresentabilityData
variable {G : Fn S} {T T' : Type} [CommRing T] [CommRing T'] {x : Sp T ⟶ S} {x' : Sp T' ⟶ S}
theorem tr_ex (r : AffineRepresentabilityData G x) (r' : AffineRepresentabilityData G x') (σ : Sp T' ⟶ Sp T) (hσ : σ ≫ x = x') :
    ∃ ρ : Sp r'.B ⟶ Sp r.B, ∀ {C : Type} [CommRing C] (s : Sp C ⟶ Sp T') (s₁ : Sp C ⟶ Sp T) {y : Sp C ⟶ S}
      (h : s ≫ x' = y) (h₁ : s₁ ≫ x = y) (a : G.obj y), s ≫ σ = s₁ → r'.cl s h a ≫ ρ = r.cl s₁ h₁ a := by
  obtain ⟨ξ, hξ⟩ := r'.surj r'.ζ rfl (𝟙 _) (Category.id_comp _)
  refine ⟨r.cl (r'.ζ ≫ σ) (by rw [Category.assoc, hσ]) ξ, fun s s₁ y h h₁ a hs => ?_⟩
  obtain ⟨β, hβ⟩ := exists_specMap_eq (r'.cl s h a)
  have h1 : spm β ≫ r'.ζ = s := by rw [hβ, r'.ovr]
  have h2 : spm β ≫ r'.ζ ≫ x' = y := by rw [← Category.assoc, h1, h]
  have h3 : G.map β h2 ξ = a := r'.inj s h _ _ (by rw [r'.nat β r'.ζ s rfl h h2 ξ h1, hξ, hβ, Category.comp_id])
  rw [← hβ, ← r.nat β _ s₁ _ h₁ h2 ξ (by rw [← Category.assoc, h1, hs]), h3]
def tr (r : AffineRepresentabilityData G x) (r' : AffineRepresentabilityData G x') (σ : Sp T' ⟶ Sp T) (hσ : σ ≫ x = x') : Sp r'.B ⟶ Sp r.B :=
  (tr_ex r r' σ hσ).choose
theorem cl_tr (r : AffineRepresentabilityData G x) (r' : AffineRepresentabilityData G x') (σ : Sp T' ⟶ Sp T) (hσ : σ ≫ x = x') {C : Type} [CommRing C]
    (s : Sp C ⟶ Sp T') (s₁ : Sp C ⟶ Sp T) {y : Sp C ⟶ S} (h : s ≫ x' = y) (h₁ : s₁ ≫ x = y) (a : G.obj y)
    (e : s ≫ σ = s₁) : r'.cl s h a ≫ tr r r' σ hσ = r.cl s₁ h₁ a := (tr_ex r r' σ hσ).choose_spec s s₁ h h₁ a e
theorem ext (r : AffineRepresentabilityData G x) {W : SmallScheme₄} {m m' : Sp r.B ⟶ W}
    (h : ∀ a : G.obj (r.ζ ≫ x), r.cl r.ζ rfl a ≫ m = r.cl r.ζ rfl a ≫ m') : m = m' := by
  obtain ⟨ξ, hξ⟩ := r.surj r.ζ rfl (𝟙 _) (Category.id_comp _)
  simpa only [hξ, Category.id_comp] using h ξ
theorem isPullback_transition₂ (r : AffineRepresentabilityData G x) (r' : AffineRepresentabilityData G x') (σ : Sp T' ⟶ Sp T) (hσ : σ ≫ x = x') :
    IsPullback (tr r r' σ hσ) r'.ζ r.ζ σ := by
  refine isPullback_aff (r'.ext fun a => ?_) fun C _ b c h => ?_
  · rw [← Category.assoc, cl_tr r r' σ hσ _ (r'.ζ ≫ σ) rfl (by rw [Category.assoc, hσ]) a rfl, r.ovr,
      ← Category.assoc, r'.ovr]
  · have h₁ : (c ≫ σ) ≫ x = c ≫ x' := by rw [Category.assoc, hσ]
    obtain ⟨a, rfl⟩ := r.surj (c ≫ σ) h₁ b h
    refine ⟨r'.cl c rfl a, ⟨cl_tr _ _ _ _ _ _ _ _ _ rfl, r'.ovr _ _ _⟩, fun k hk => ?_⟩
    obtain ⟨a', rfl⟩ := r'.surj c rfl k hk.2
    rw [r.inj _ h₁ a' a (by rw [← hk.1, cl_tr _ _ _ _ _ _ _ h₁ _ rfl])]
end AffineRepresentabilityData
def AffineOpenSections (U : S.affineOpens) : Type := Γ(S, U)
instance (U : S.affineOpens) : CommRing (AffineOpenSections U) := inferInstanceAs (CommRing Γ(S, U))
def io (U : S.affineOpens) : Sp (AffineOpenSections U) ≅ U.1 := U.2.isoSpec.symm
def fr (U : S.affineOpens) : Sp (AffineOpenSections U) ⟶ S := (io U).hom ≫ U.1.ι
instance (U : S.affineOpens) : IsOpenImmersion (fr U) := by unfold fr; infer_instance
theorem range_fr (U : S.affineOpens) : Set.range (fr U).base = U.1 := U.2.range_fromSpec
theorem aff_iso (Z : SmallScheme₄) [IsAffine Z] : ∃ (B : Type) (_ : CommRing B), Nonempty (Sp B ≅ Z) :=
  ⟨Γ(Z, ⊤), inferInstance, ⟨Z.isoSpec.symm⟩⟩
structure Ch {T : Type} [CommRing T] (y : Sp T ⟶ S) (p : Sp T) (W : S.Opens) where
  C : Type
  [cr : CommRing C]
  φ : T →+* C
  op : IsOpenImmersion (spm φ)
  mem : p ∈ Set.range (spm φ).base
  U : S.affineOpens
  le : U.1 ≤ W
  s : Sp C ⟶ Sp (AffineOpenSections U)
  w : s ≫ fr U = spm φ ≫ y
attribute [instance] Ch.cr Ch.op
theorem Ch.ex {T : Type} [CommRing T] (y : Sp T ⟶ S) (p : Sp T) (W : S.Opens) (h : y.base p ∈ W) :
    Nonempty (Ch y p W) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hpU, hUW⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open h W.2
  obtain ⟨_, ⟨V, hV, rfl⟩, hpV, hVU⟩ := (Sp T).isBasis_affineOpens.exists_subset_of_mem_open
    (show p ∈ y ⁻¹ᵁ U from hpU) (y ⁻¹ᵁ U).2
  obtain ⟨φ, hφ⟩ := exists_specMap_eq (fr ⟨V, hV⟩)
  have hr : Set.range (fr ⟨V, hV⟩ ≫ y).base ⊆ Set.range (fr ⟨U, hU⟩).base := by
    rintro _ ⟨q, rfl⟩
    rw [range_fr]
    exact hVU (range_fr ⟨V, hV⟩ ▸ ⟨q, rfl⟩ : (fr ⟨V, hV⟩).base q ∈ (V : Set _))
  have h1 : IsOpenImmersion (spm φ) := by rw [hφ]; infer_instance
  have h2 : p ∈ Set.range (spm φ).base := by rw [hφ, range_fr]; exact hpV
  have h3 : IsOpenImmersion.lift (fr ⟨U, hU⟩) (fr ⟨V, hV⟩ ≫ y) hr ≫ fr ⟨U, hU⟩ = spm φ ≫ y := by
    rw [hφ]; exact IsOpenImmersion.lift_fac _ _ _
  exact ⟨⟨_, φ, h1, h2, ⟨U, hU⟩, hUW, _, h3⟩⟩
def cov {T : Type} [CommRing T] {y : Sp T ⟶ S} {W : Sp T → S.Opens} (c : ∀ p, Ch y p (W p)) : (Sp T).OpenCover :=
  Scheme.Cover.mkOfCovers (Sp T) (fun p => Sp (c p).C) (fun p => spm (c p).φ)
    (fun p => by obtain ⟨q, hq⟩ := (c p).mem; exact ⟨p, q, hq⟩)
theorem affineChart_hom_ext {T : Type} [CommRing T] (y : Sp T ⟶ S) (W : S.Opens) (hW : ∀ p, y.base p ∈ W) {Y : SmallScheme₄}
    {m m' : Sp T ⟶ Y} (h : ∀ p (c : Ch y p W), spm c.φ ≫ m = spm c.φ ≫ m') : m = m' :=
  (cov (W := fun _ => W) fun p => (Ch.ex y p W (hW p)).some).hom_ext _ _ fun p => h p _
theorem affineChart_exists_glue {T : Type} [CommRing T] {y : Sp T ⟶ S} (c : ∀ p, Ch y p ⊤) {Y : SmallScheme₄} (m : ∀ p, Sp (c p).C ⟶ Y)
    (h : ∀ (p q : Sp T) (C : Type) [CommRing C] (α : (c p).C →+* C) (β : (c q).C →+* C),
      spm α ≫ spm (c p).φ = spm β ≫ spm (c q).φ → spm α ≫ m p = spm β ≫ m q) :
    ∃ n : Sp T ⟶ Y, ∀ p, spm (c p).φ ≫ n = m p := by
  refine ⟨(cov c).glueMorphisms m fun p q => ?_, fun p => (cov c).ι_glueMorphisms _ _ p⟩
  change pullback.fst (spm (c p).φ) (spm (c q).φ) ≫ m p = pullback.snd (spm (c p).φ) (spm (c q).φ) ≫ m q
  obtain ⟨E, _, ⟨e⟩⟩ := aff_iso (pullback (spm (c p).φ) (spm (c q).φ))
  obtain ⟨α, hα⟩ := exists_specMap_eq (e.hom ≫ pullback.fst _ _)
  obtain ⟨β, hβ⟩ := exists_specMap_eq (e.hom ≫ pullback.snd _ _)
  rw [← cancel_epi e.hom, ← Category.assoc, ← Category.assoc, ← hα, ← hβ]
  exact h p q E α β (by rw [hα, hβ, Category.assoc, Category.assoc, pullback.condition])
end UnitaryShimuraModels.Md
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.Md
variable {S : SmallScheme₄}
def inc {U V : S.affineOpens} (h : U ≤ V) : Sp (AffineOpenSections U) ⟶ Sp (AffineOpenSections V) :=
  (io U).hom ≫ S.homOfLE h ≫ (io V).inv
theorem inc_from {U V : S.affineOpens} (h : U ≤ V) : inc h ≫ (fr V) = (fr U) := by
  simp [inc, fr]
theorem glue (G : Fn S) (hG : ∀ (T : Type) [CommRing T] (x : Sp T ⟶ S), FinRep (G.loc x)) : FinRep G := by
  have r : ∀ {T : Type} [CommRing T] (x : Sp T ⟶ S), AffineRepresentabilityData G x := fun x => (AffineRepresentabilityData.ex (hG _ x)).some
  let rU : ∀ U : S.affineOpens, AffineRepresentabilityData G (fr U) := fun U => r _
  obtain ⟨M, f, ι, hop, hpb, hρ, -, hP⟩ :=
    Scheme.exists_hom_isPullback_opensInclusion_of_forall_affineOpens_isPullback S (fun U => Sp (rU U).B)
      (fun U => (rU U).ζ ≫ (io U).hom) (fun {U V} h => (rU V).tr (rU U) (inc h) (inc_from h))
      (fun U => (rU U).ext fun a => by
        rw [Category.comp_id]
        exact AffineRepresentabilityData.cl_tr _ _ _ _ _ _ _ _ _ (by rw [← cancel_mono (fr U), Category.assoc, inc_from]))
      (fun {U V W} h₁ h₂ => (rU U).ext fun a => by
        rw [← Category.assoc, AffineRepresentabilityData.cl_tr _ _ _ _ _ _ _ (by rw [Category.assoc, inc_from]) a rfl,
          AffineRepresentabilityData.cl_tr _ _ _ _ _ ((rU U).ζ ≫ inc (h₁.trans h₂)) _ (by rw [Category.assoc, inc_from]) a
            (by rw [← cancel_mono (fr W)]; simp only [Category.assoc, inc_from]),
          AffineRepresentabilityData.cl_tr _ _ _ _ _ _ _ _ a rfl])
      (fun {U V} h => ((rU V).isPullback_transition₂ (rU U) (inc h) (inc_from h)).of_iso (Iso.refl _) (Iso.refl _)
        (io U) (io V) (by simp) (by simp) (by simp) (by simp [inc]))
  have hw : ∀ U : S.affineOpens, ι U ≫ f = (rU U).ζ ≫ (fr U) := fun U => by
    rw [← (hpb U).w, Category.assoc]; rfl
  have ind : ∀ (T : Type) [CommRing T] (y : Sp T ⟶ S) (a : G.obj y) (U V : S.affineOpens) (s : Sp T ⟶ Sp (AffineOpenSections U))
      (s' : Sp T ⟶ Sp (AffineOpenSections V)) (h : s ≫ (fr U) = y) (h' : s' ≫ (fr V) = y),
      (rU U).cl s h a ≫ ι U = (rU V).cl s' h' a ≫ ι V := by
    intro T _ y a U V s s' h h'
    have k : ∀ (U : S.affineOpens) (s : Sp T ⟶ Sp (AffineOpenSections U)) (h : s ≫ (fr U) = y) (p : Sp T),
        y.base p ∈ U.1 := fun U s h p => by
      rw [← h]; exact (range_fr U ▸ ⟨s.base p, rfl⟩ : (fr U).base (s.base p) ∈ (U.1 : Set S))
    have k2 : ∀ (U : S.affineOpens) (s : Sp T ⟶ Sp (AffineOpenSections U)) (h : s ≫ (fr U) = y) p W (c : Ch y p W)
        (hc : c.U ≤ U), spm c.φ ≫ (rU U).cl s h a ≫ ι U = (rU c.U).cl c.s c.w (G.map c.φ rfl a) ≫ ι c.U := by
      intro U s h p W c hc
      rw [← hρ hc, ← Category.assoc, ← Category.assoc,
        ← (rU U).nat c.φ s _ h (by rw [Category.assoc, h]) rfl a rfl]
      congr 1
      exact (AffineRepresentabilityData.cl_tr _ _ _ _ _ _ _ _ _ (by
        rw [← cancel_mono (fr U), Category.assoc, inc_from, c.w, Category.assoc, h])).symm
    exact affineChart_hom_ext y (U.1 ⊓ V.1) (fun p => ⟨k U s h p, k V s' h' p⟩) fun p c => by
      rw [k2 U s h p _ c (c.le.trans inf_le_left), k2 V s' h' p _ c (c.le.trans inf_le_right)]
  have ex : ∀ (T : Type) [CommRing T] (y : Sp T ⟶ S) (a : G.obj y), ∃ m : Sp T ⟶ M,
      ∀ (C : Type) [CommRing C] (φ : T →+* C) (U : S.affineOpens) (s : Sp C ⟶ Sp (AffineOpenSections U)) (y' : Sp C ⟶ S)
        (h : s ≫ (fr U) = y') (h' : spm φ ≫ y = y'), spm φ ≫ m = (rU U).cl s h (G.map φ h' a) ≫ ι U := by
    intro T _ y a
    let c : ∀ p, Ch y p ⊤ := fun p => (Ch.ex y p ⊤ trivial).some
    have k : ∀ (C : Type) [CommRing C] (φ : T →+* C) (U : S.affineOpens) (s : Sp C ⟶ Sp (AffineOpenSections U)) (y' : Sp C ⟶ S)
        (h : s ≫ (fr U) = y') (h' : spm φ ≫ y = y') (C' : Type) [CommRing C'] (α : C →+* C') (χ : T →+* C')
        (e : α.comp φ = χ), spm α ≫ (rU U).cl s h (G.map φ h' a) ≫ ι U =
          (rU U).cl (spm α ≫ s) (by rw [← e, specMap_ringHom_comp₂, Category.assoc, Category.assoc, h, h']) (G.map χ rfl a) ≫ ι U := by
      intro C _ φ U s y' h h' C' _ α χ e
      subst e
      have e1 : spm α ≫ y' = spm (α.comp φ) ≫ y := by rw [specMap_ringHom_comp₂, Category.assoc, h']
      rw [← Category.assoc, ← (rU U).nat α s _ h (by rw [← e1, Category.assoc, h]) e1 _ rfl, G.map_comp]
    obtain ⟨m, hm⟩ := affineChart_exists_glue c (fun p => (rU (c p).U).cl (c p).s (c p).w (G.map (c p).φ rfl a) ≫ ι (c p).U)
      fun p q C _ α β e => by
        rw [k _ _ _ _ _ _ _ _ α _ rfl, k _ _ _ _ _ _ _ _ β (α.comp (c p).φ)
          (eq_of_specMap_eq₄ (by rw [specMap_ringHom_comp₂, specMap_ringHom_comp₂, e]))]
        exact ind _ _ _ _ _ _ _ _ _
    refine ⟨m, fun C _ φ U s y' h h' => ?_⟩
    let 𝒰 := (cov c).pullback₁ (spm φ)
    refine Scheme.Cover.hom_ext 𝒰 _ _ fun p => ?_
    change pullback.fst (spm φ) (spm (c p).φ) ≫ _ = pullback.fst (spm φ) (spm (c p).φ) ≫ _
    obtain ⟨E, _, ⟨e⟩⟩ := aff_iso (pullback (spm φ) (spm (c p).φ))
    obtain ⟨α, hα⟩ := exists_specMap_eq (e.hom ≫ pullback.fst _ _)
    obtain ⟨β, hβ⟩ := exists_specMap_eq (e.hom ≫ pullback.snd _ _)
    have e1 : spm α ≫ spm φ = spm β ≫ spm (c p).φ := by
      rw [hα, hβ, Category.assoc, Category.assoc, pullback.condition]
    rw [← cancel_epi e.hom, ← Category.assoc, ← Category.assoc e.hom, ← hα, ← Category.assoc, e1, Category.assoc,
      hm, k _ _ _ _ _ _ _ _ α _ rfl, k _ _ _ _ _ _ _ _ β (α.comp φ) (eq_of_specMap_eq₄ (by rw [specMap_ringHom_comp₂, specMap_ringHom_comp₂, e1]))]
    exact ind _ _ _ _ _ _ _ _ _
  choose m hm using ex
  have nat : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') {x : Sp T ⟶ S} {x' : Sp T' ⟶ S}
      (h : spm ψ ≫ x = x') (a : G.obj x), m _ _ (G.map ψ h a) = spm ψ ≫ m _ _ a := by
    intro T T' _ _ ψ x x' h a
    refine affineChart_hom_ext x' ⊤ (fun _ => trivial) fun p c => ?_
    rw [hm _ _ _ _ c.φ c.U c.s _ c.w rfl, ← Category.assoc, ← specMap_ringHom_comp₂,
      hm _ _ _ _ _ c.U c.s _ c.w (by rw [specMap_ringHom_comp₂, Category.assoc, h]), G.map_comp]
  have inj : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ S} (a a' : G.obj x), m _ _ a = m _ _ a' → a = a' := by
    intro T _ x a a' h
    refine (r x).inj (𝟙 _) (Category.id_comp _) _ _ (affineChart_hom_ext x ⊤ (fun _ => trivial) fun p c => ?_)
    have := hop c.U
    have h1 := (hm _ _ a _ c.φ c.U c.s _ c.w rfl).symm.trans (h ▸ hm _ _ a' _ c.φ c.U c.s _ c.w rfl)
    rw [← (r x).nat c.φ _ (spm c.φ) _ rfl rfl a (Category.comp_id _),
      ← (r x).nat c.φ _ (spm c.φ) _ rfl rfl a' (Category.comp_id _), (rU _).inj _ _ _ _ ((cancel_mono _).1 h1)]
  refine ⟨M, f, hP @IsFinite fun U => ?_, ⟨⟨fun a => m _ _ a, fun {T _ x} a => ?_, nat, inj, fun {T _ x} z hz => ?_⟩⟩⟩
  · have := (rU U).fin
    infer_instance
  · refine affineChart_hom_ext x ⊤ (fun _ => trivial) fun p c => ?_
    rw [← Category.assoc, hm _ _ _ _ c.φ c.U c.s _ c.w rfl, Category.assoc, hw, ← Category.assoc, AffineRepresentabilityData.ovr, c.w]
  · let c : ∀ p, Ch x p ⊤ := fun p => (Ch.ex x p ⊤ trivial).some
    have k : ∀ p, ∃ a : G.obj (spm (c p).φ ≫ x), m _ _ a = spm (c p).φ ≫ z := fun p => by
      have w : ((c p).s ≫ (io (c p).U).hom) ≫ (c p).U.1.ι = (spm (c p).φ ≫ z) ≫ f := by
        rw [Category.assoc, Category.assoc, hz, ← (c p).w]; rfl
      obtain ⟨a, ha⟩ := (rU (c p).U).surj (c p).s (c p).w ((hpb _).lift _ _ w) (by
        rw [← cancel_mono (io (c p).U).hom, Category.assoc]; exact (hpb _).lift_fst _ _ w)
      refine ⟨a, ?_⟩
      have := hm _ _ a _ (RingHom.id _) _ _ _ (c p).w (by rw [specMap_ringHom_id₆, Category.id_comp])
      rw [G.map_id, ha, specMap_ringHom_id₆, Category.id_comp] at this
      rw [this]; exact (hpb _).lift_snd _ _ w
    choose a ha using k
    obtain ⟨n, hn⟩ := affineChart_exists_glue c (fun p => (r x).cl (spm (c p).φ) rfl (a p)) fun p q C _ α β e => by
      have e1 : spm β ≫ spm (c q).φ ≫ x = spm α ≫ spm (c p).φ ≫ x := by rw [← Category.assoc, ← e, Category.assoc]
      rw [← (r x).nat α _ _ rfl (Category.assoc _ _ _) rfl _ rfl,
        ← (r x).nat β _ _ rfl (Category.assoc _ _ _) e1 _ e.symm,
        inj (G.map α rfl (a p)) (G.map β e1 (a q)) (by
          rw [nat, nat, ha, ha, ← Category.assoc, e, Category.assoc])]
    obtain ⟨b, hb⟩ := (r x).surj (𝟙 _) (Category.id_comp _) n ((cov c).hom_ext _ _ fun p => by
      change spm (c p).φ ≫ _ = spm (c p).φ ≫ _
      rw [← Category.assoc, hn, AffineRepresentabilityData.ovr, Category.comp_id])
    refine ⟨b, (cov c).hom_ext _ _ fun p => ?_⟩
    change spm (c p).φ ≫ _ = spm (c p).φ ≫ _
    rw [← ha, ← nat (c p).φ rfl b, (r x).inj (spm (c p).φ) rfl (G.map (c p).φ rfl b) (a p) (by
      rw [(r x).nat (c p).φ (𝟙 _) _ (Category.id_comp _) rfl rfl b (Category.comp_id _), hb, hn])]
end UnitaryShimuraModels.Md
end
end
