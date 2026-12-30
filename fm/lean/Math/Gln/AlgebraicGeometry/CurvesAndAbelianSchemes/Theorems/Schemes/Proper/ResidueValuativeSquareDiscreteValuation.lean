import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DiscreteValuationRings.DominatingLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.DominatingDiscreteValuationRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Subalgebras.KrullAkizuki
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_IsLocalRing_exists_valuationSubring_isDiscreteValuationRing_dominates_finite_residueField

set_option autoImplicit false

universe u v w

open IsLocalRing

namespace FiniteLengthFiniteResidueField

theorem finite_of_isFiniteLength {A : Type u} [CommRing A] [IsLocalRing A] [Finite (ResidueField A)]
    {M : Type v} [AddCommGroup M] [Module A M] (hM : IsFiniteLength A M) : Finite M := by
  induction hM with
  | of_subsingleton => infer_instance
  | @of_simple_quotient M _ _ N hsimp hN ih =>

    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
    have hI' : I = maximalIdeal A := (IsLocalRing.eq_maximalIdeal hI)
    haveI : Finite (A ⧸ I) := by rw [hI']; exact ‹Finite (ResidueField A)›
    haveI : Finite (M ⧸ N) := Finite.of_equiv _ e.toEquiv.symm
    haveI : Finite N := ih

    have hs : Function.Surjective (N.mkQ) := Submodule.mkQ_surjective N
    choose s hs' using hs
    refine Finite.of_injective (fun m : M => (⟨m - s (N.mkQ m), ?_⟩, N.mkQ m) : M → N × (M ⧸ N)) ?_
    · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hs', sub_self]
    · intro m m' h
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      exact sub_left_inj.mp h1

end FiniteLengthFiniteResidueField

theorem solution
    {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] (hA : ringKrullDim A = 1)
    [Finite (ResidueField A)]
    {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
    {L : Type w} [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L] :
    ∃ V : ValuationSubring L, IsDiscreteValuationRing ↥V ∧
      (∀ a : A, algebraMap A L a ∈ V) ∧
      (∀ a : A, a ∈ maximalIdeal A ↔ algebraMap A L a ∈ V.nonunits) ∧
      Finite (ResidueField ↥V) := by
  classical

  have hA' : ¬ IsField A := fun hF => by
    have h0 : ringKrullDim A = 0 := by
      letI := hF.toField
      exact ringKrullDim_eq_zero_of_field A
    rw [h0] at hA; exact zero_ne_one hA
  haveI : Ring.KrullDimLE 1 A := (Ring.krullDimLE_iff).mpr hA.le

  obtain ⟨V₀, hV₀, hAV₀, hmV₀⟩ :=
    IsLocalRing.exists_valuationSubring_isDiscreteValuationRing_dominates hA' K
  obtain ⟨V, hV, hV₀V, hmV₀V⟩ :=
    ValuationSubring.exists_isDiscreteValuationRing_dominates_of_finiteDimensional (E := L) V₀ hV₀
  have hAV : ∀ a : A, algebraMap A L a ∈ V := fun a => by
    rw [IsScalarTower.algebraMap_apply A K L]; exact hV₀V _ (hAV₀ a)
  have hdom : ∀ a : A, a ∈ maximalIdeal A ↔ algebraMap A L a ∈ V.nonunits := by
    intro a
    constructor
    · intro ha
      rw [IsScalarTower.algebraMap_apply A K L]
      have h1 : algebraMap A K a ∈ V₀.nonunits := (hmV₀ a).mp ha
      obtain ⟨hmem, hmax⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp h1
      exact hmV₀V ⟨algebraMap A K a, hmem⟩ hmax
    · intro ha
      by_contra hna
      have hu : IsUnit a := by
        rwa [mem_maximalIdeal, mem_nonunits_iff, not_not] at hna
      obtain ⟨hmem, hmax⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp ha
      apply (mem_maximalIdeal _).mp hmax
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      refine ⟨⟨⟨algebraMap A L a, hmem⟩, ⟨algebraMap A L b, hAV b⟩, ?_, ?_⟩, rfl⟩
      · apply Subtype.ext; show algebraMap A L a * algebraMap A L b = 1; rw [← map_mul, hb, map_one]
      · apply Subtype.ext; show algebraMap A L b * algebraMap A L a = 1; rw [← map_mul, mul_comm, hb, map_one]
  refine ⟨V, hV, hAV, hdom, ?_⟩

  let VB : Subalgebra A L :=
    { carrier := V
      mul_mem' := fun hx hy => V.mul_mem _ _ hx hy
      one_mem' := V.one_mem
      add_mem' := fun hx hy => V.add_mem _ _ hx hy
      zero_mem' := V.zero_mem
      algebraMap_mem' := hAV }
  obtain ⟨-, -, hKA⟩ :=
    Subalgebra.isNoetherianRing_and_dimensionLEOne_of_isFractionRing_of_finite (K := K) VB

  let e : ↥VB ≃+* ↥V := RingEquiv.subsemiringCongr rfl
  have hJ : (maximalIdeal ↥V).comap e.toRingHom ≠ ⊥ := by
    intro h
    apply IsDiscreteValuationRing.not_a_field ↥V
    have : maximalIdeal ↥V = ((maximalIdeal ↥V).comap e.toRingHom).map e.toRingHom :=
      (Ideal.map_comap_of_surjective _ e.surjective _).symm
    rw [this, h, Ideal.map_bot]
  have hfl := hKA _ hJ
  haveI : Finite (↥VB ⧸ (maximalIdeal ↥V).comap e.toRingHom) := FiniteLengthFiniteResidueField.finite_of_isFiniteLength hfl
  exact Finite.of_surjective (Ideal.quotientMap (maximalIdeal ↥V) e.toRingHom le_rfl)
    (Ideal.quotientMap_surjective e.surjective)
end S_IsLocalRing_exists_valuationSubring_isDiscreteValuationRing_dominates_finite_residueField
end FermatProofs
end
section

set_option autoImplicit false

universe u v w

p2m_open "IsLocalRing~exists_valuationSubring_isDiscreteValuationRing_dominates"

theorem IsLocalRing.exists_valuationSubring_isDiscreteValuationRing_dominates_finite_residueField
    {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] (hA : ringKrullDim A = 1)
    [Finite (ResidueField A)]
    {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
    {L : Type w} [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L] :
    ∃ V : ValuationSubring L, IsDiscreteValuationRing ↥V ∧
      (∀ a : A, algebraMap A L a ∈ V) ∧
      (∀ a : A, a ∈ maximalIdeal A ↔ algebraMap A L a ∈ V.nonunits) ∧
      Finite (ResidueField ↥V) := by p2m_exact_reverting @_root_.FermatProofs.S_IsLocalRing_exists_valuationSubring_isDiscreteValuationRing_dominates_finite_residueField.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_valuativeCommSq_isDiscreteValuationRing_finite_residueField_of_specializes

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SpecializationValuativeSquare

open IsLocalRing

section alg

variable {C : Type u} [CommRing C] [IsNoetherianRing C]
  (𝔮 𝔪 : Ideal C) [𝔮.IsPrime] [h𝔪 : 𝔪.IsMaximal]

abbrev mbar : Ideal (C ⧸ 𝔮) := 𝔪.map (Ideal.Quotient.mk 𝔮)

theorem comap_mk_quotientIdeal_eq (hqm : 𝔮 ≤ 𝔪) : (mbar 𝔮 𝔪).comap (Ideal.Quotient.mk 𝔮) = 𝔪 := by
  rw [mbar, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.mpr hqm]

theorem quotientIdeal_isMaximal (hqm : 𝔮 ≤ 𝔪) : (mbar 𝔮 𝔪).IsMaximal := by
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk 𝔮) Ideal.Quotient.mk_surjective h𝔪 with h | h
  · exfalso
    have := comap_mk_quotientIdeal_eq 𝔮 𝔪 hqm
    rw [mbar] at this
    rw [h, Ideal.comap_top] at this
    exact h𝔪.ne_top this.symm
  · exact h

theorem eq_bot_of_lt_quotientIdeal (hqm : 𝔮 ≤ 𝔪)
    (hcov : ∀ p : Ideal C, p.IsPrime → 𝔮 ≤ p → p ≤ 𝔪 → p = 𝔮 ∨ p = 𝔪)
    (P : Ideal (C ⧸ 𝔮)) [P.IsPrime] (hP : P < mbar 𝔮 𝔪) : P = ⊥ := by
  have h1 : 𝔮 ≤ P.comap (Ideal.Quotient.mk 𝔮) := fun c hc => by
    show Ideal.Quotient.mk 𝔮 c ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hc]; exact P.zero_mem
  have h2 : P.comap (Ideal.Quotient.mk 𝔮) ≤ 𝔪 := by
    rw [← comap_mk_quotientIdeal_eq 𝔮 𝔪 hqm]; exact Ideal.comap_mono hP.le
  rcases hcov _ (Ideal.IsPrime.comap _) h1 h2 with h | h
  · have : P = (P.comap (Ideal.Quotient.mk 𝔮)).map (Ideal.Quotient.mk 𝔮) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm
    rw [this, h, Ideal.map_quotient_self]
  · exfalso
    have : P = mbar 𝔮 𝔪 := by
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P, h]
    exact hP.ne this

theorem height_quotientIdeal_of_covBy (hqm : 𝔮 ≤ 𝔪) (hne : 𝔮 ≠ 𝔪)
    (hcov : ∀ p : Ideal C, p.IsPrime → 𝔮 ≤ p → p ≤ 𝔪 → p = 𝔮 ∨ p = 𝔪) :
    haveI := quotientIdeal_isMaximal 𝔮 𝔪 hqm
    (mbar 𝔮 𝔪).height = 1 := by
  haveI := quotientIdeal_isMaximal 𝔮 𝔪 hqm
  apply le_antisymm
  · refine (Ideal.height_le_iff (n := 1)).mpr fun P hP hPlt => ?_
    haveI := hP
    rw [eq_bot_of_lt_quotientIdeal 𝔮 𝔪 hqm hcov P hPlt, Ideal.height_bot]
    exact zero_lt_one
  · rw [ENat.one_le_iff_ne_zero]
    intro h0
    rw [Ideal.height_eq_zero_iff] at h0
    have hb : mbar 𝔮 𝔪 = ⊥ := le_bot_iff.mp (h0.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le)
    apply hne
    rw [← comap_mk_quotientIdeal_eq 𝔮 𝔪 hqm, hb, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

end alg

end SpecializationValuativeSquare

theorem solution
    {C : Type u} [CommRing C] [IsNoetherianRing C] (hfin : ∀ (m : Ideal C) [m.IsMaximal], Finite (C ⧸ m))
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of C)) [LocallyOfFiniteType g]
    (x : X) (t : ↥(Spec (CommRingCat.of C))) (ht : IsClosed ({t} : Set ↥(Spec (CommRingCat.of C))))
    (hxt : g.base x ⤳ t) (hne : g.base x ≠ t)
    (hcov : ∀ p : Ideal C, p.IsPrime → (g.base x).asIdeal ≤ p → p ≤ t.asIdeal → p = (g.base x).asIdeal ∨ p = t.asIdeal) :
    ∃ S : ValuativeCommSq g, IsDiscreteValuationRing S.R ∧ Finite (IsLocalRing.ResidueField S.R) ∧
      S.i₂.base (IsLocalRing.closedPoint S.R) = t ∧ Set.range S.i₁.base ⊆ closure {x} := by
  classical

  set 𝔮 : Ideal C := (g.base x).asIdeal with h𝔮def
  have hmax : t.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp ht
  haveI := hmax
  have hqm : 𝔮 ≤ t.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hxt
  have hneI : 𝔮 ≠ t.asIdeal := fun h => hne (PrimeSpectrum.ext h)

  haveI hmb : (SpecializationValuativeSquare.mbar 𝔮 t.asIdeal).IsMaximal := SpecializationValuativeSquare.quotientIdeal_isMaximal 𝔮 t.asIdeal hqm
  let R₀ : Type u := C ⧸ 𝔮
  let A : Type u := Localization.AtPrime (SpecializationValuativeSquare.mbar 𝔮 t.asIdeal)
  let K₀ : Type u := FractionRing R₀
  haveI : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors (M := (SpecializationValuativeSquare.mbar 𝔮 t.asIdeal).primeCompl) A
    (Ideal.primeCompl_le_nonZeroDivisors _)
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing (SpecializationValuativeSquare.mbar 𝔮 t.asIdeal).primeCompl A inferInstance
  have hdim : ringKrullDim A = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (SpecializationValuativeSquare.mbar 𝔮 t.asIdeal) A,
      SpecializationValuativeSquare.height_quotientIdeal_of_covBy 𝔮 t.asIdeal hqm hneI hcov]
    rfl
  haveI : Finite (IsLocalRing.ResidueField A) := by
    haveI : Finite (C ⧸ t.asIdeal) := hfin t.asIdeal
    have e1 : (R₀ ⧸ SpecializationValuativeSquare.mbar 𝔮 t.asIdeal) ≃+* A ⧸ IsLocalRing.maximalIdeal A :=
      IsLocalization.AtPrime.equivQuotMaximalIdeal (SpecializationValuativeSquare.mbar 𝔮 t.asIdeal) A
    have e2 : (R₀ ⧸ SpecializationValuativeSquare.mbar 𝔮 t.asIdeal) ≃+* C ⧸ t.asIdeal := DoubleQuot.quotQuotEquivQuotOfLE hqm
    exact Finite.of_equiv _ (e2.symm.trans e1).toEquiv

  let iK : C →+* K₀ := (algebraMap R₀ K₀).comp (Ideal.Quotient.mk 𝔮)
  have hiK : RingHom.ker iK = 𝔮 := by
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R₀ K₀),
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  let XK := pullback g (Spec.map (CommRingCat.ofHom iK))
  haveI : JacobsonSpace XK := LocallyOfFiniteType.jacobsonSpace (pullback.snd g (Spec.map (CommRingCat.ofHom iK)))

  let pt : Spec (CommRingCat.of K₀) := IsLocalRing.closedPoint K₀
  have hpt : g.base x = (Spec.map (CommRingCat.ofHom iK)).base pt := by
    apply PrimeSpectrum.ext
    rw [Spec.map_apply]
    show 𝔮 = Ideal.comap iK (IsLocalRing.maximalIdeal K₀)
    rw [(IsLocalRing.isField_iff_maximalIdeal_eq).mp (Field.toIsField K₀), ← RingHom.ker_eq_comap_bot, hiK]
  obtain ⟨x', hx'1, -⟩ := Scheme.Pullback.exists_preimage_pullback x pt hpt

  obtain ⟨z', hz'cl, hz'c⟩ := nonempty_inter_closedPoints (Z := closure {x'}) ⟨x', subset_closure rfl⟩
    isClosed_closure.isLocallyClosed
  rw [mem_closedPoints_iff] at hz'c
  have hxz : x ⤳ (pullback.fst g (Spec.map (CommRingCat.ofHom iK))).base z' := by
    rw [← hx'1]
    exact (specializes_iff_mem_closure.mpr hz'cl).map (pullback.fst g _).continuous

  let L : Type u := XK.residueField z'
  let ψ : CommRingCat.of K₀ ⟶ XK.residueField z' :=
    Spec.preimage (XK.fromSpecResidueField z' ≫ pullback.snd g (Spec.map (CommRingCat.ofHom iK)))
  have hψ : Spec.map ψ = XK.fromSpecResidueField z' ≫ pullback.snd g _ := Spec.map_preimage _
  haveI : IsClosedImmersion (XK.fromSpecResidueField z') := isClosed_singleton_iff_isClosedImmersion.mp hz'c
  have hfinψ : ψ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, hψ]
    exact (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace).mpr inferInstance
  letI algKL : Algebra K₀ L := ψ.hom.toAlgebra
  haveI : Module.Finite K₀ L := hfinψ
  letI algAL : Algebra A L := (ψ.hom.comp (algebraMap A K₀)).toAlgebra
  haveI : IsScalarTower A K₀ L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  obtain ⟨V, hVdvr, hVsub, hVdom, hVfin⟩ :=
    IsLocalRing.exists_valuationSubring_isDiscreteValuationRing_dominates_finite_residueField (A := A) hdim (K := K₀) (L := L)
  let jV : A →+* ↥V := (algebraMap A L).codRestrict V hVsub
  let φC : C →+* ↥V := jV.comp ((algebraMap R₀ A).comp (Ideal.Quotient.mk 𝔮))

  have hcomm : ψ.hom.comp iK = (algebraMap (↥V) L).comp φC := by
    ext c
    show ψ.hom (algebraMap R₀ K₀ (Ideal.Quotient.mk 𝔮 c)) = algebraMap A L (algebraMap R₀ A (Ideal.Quotient.mk 𝔮 c))
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R₀ A K₀]
  have w : (XK.fromSpecResidueField z' ≫ pullback.fst g (Spec.map (CommRingCat.ofHom iK))) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap (↥V) L)) ≫ Spec.map (CommRingCat.ofHom φC) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← hψ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext1
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    exact hcomm
  let Sq : ValuativeCommSq g :=
    ValuativeCommSq.mk (R := ↥V) (K := L) (XK.fromSpecResidueField z' ≫ pullback.fst g (Spec.map (CommRingCat.ofHom iK)))
      (Spec.map (CommRingCat.ofHom φC)) ⟨w⟩
  refine ⟨Sq, hVdvr, hVfin, ?_, ?_⟩
  ·
    apply PrimeSpectrum.ext
    show ((Spec.map (CommRingCat.ofHom φC)).base (IsLocalRing.closedPoint ↥V)).asIdeal = t.asIdeal
    rw [Spec.map_apply]
    show Ideal.comap φC (IsLocalRing.maximalIdeal ↥V) = t.asIdeal
    have h1 : Ideal.comap jV (IsLocalRing.maximalIdeal ↥V) = IsLocalRing.maximalIdeal A := by
      ext a
      rw [Ideal.mem_comap, hVdom a, ← ValuationSubring.coe_mem_nonunits_iff]
      rfl
    rw [show Ideal.comap φC (IsLocalRing.maximalIdeal ↥V) =
        ((Ideal.comap jV (IsLocalRing.maximalIdeal ↥V)).comap (algebraMap R₀ A)).comap (Ideal.Quotient.mk 𝔮) by
      rw [Ideal.comap_comap, Ideal.comap_comap], h1]
    rw [← Ideal.under_def, Localization.AtPrime.under_maximalIdeal]
    exact SpecializationValuativeSquare.comap_mk_quotientIdeal_eq 𝔮 t.asIdeal hqm
  ·
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact specializes_iff_mem_closure.mp hxz
end S_AlgebraicGeometry_exists_valuativeCommSq_isDiscreteValuationRing_finite_residueField_of_specializes
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_valuativeCommSq_isDiscreteValuationRing_finite_residueField_of_specializes
    {C : Type u} [CommRing C] [IsNoetherianRing C] (hfin : ∀ (m : Ideal C) [m.IsMaximal], Finite (C ⧸ m))
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of C)) [LocallyOfFiniteType g]
    (x : X) (t : ↥(Spec (CommRingCat.of C))) (ht : IsClosed ({t} : Set ↥(Spec (CommRingCat.of C))))
    (hxt : g.base x ⤳ t) (hne : g.base x ≠ t)
    (hcov : ∀ p : Ideal C, p.IsPrime → (g.base x).asIdeal ≤ p → p ≤ t.asIdeal → p = (g.base x).asIdeal ∨ p = t.asIdeal) :
    ∃ S : ValuativeCommSq g, IsDiscreteValuationRing S.R ∧ Finite (IsLocalRing.ResidueField S.R) ∧
      S.i₂.base (IsLocalRing.closedPoint S.R) = t ∧ Set.range S.i₁.base ⊆ closure {x} := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_valuativeCommSq_isDiscreteValuationRing_finite_residueField_of_specializes.solution
end
