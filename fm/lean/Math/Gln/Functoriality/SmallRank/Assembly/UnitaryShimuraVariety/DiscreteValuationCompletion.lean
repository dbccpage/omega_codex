import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DiscreteValuationRings.AdicCompletion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.LocalRings.KrullDimensionOneQuotientAvoiding
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Proper.ResidueValuativeSquareDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.FiniteResidueFieldClosedPoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.MorphismFromSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.AffineHom
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.LineBundleAlgebraicExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.AbelianSchemeIsNeronModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.TrivialOfIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianExtensionOverDiscreteValuationRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianDiscreteRosatiCompatibleOfGenericFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.JacobianTrivialKernelOverLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianFibreSectionsSpecialization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DiscreteValuationRings.FiniteFieldExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.TrivialDescendsFieldExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.DescentAlongInjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverField
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.CentralDegrees
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ReducedCharZero
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.SmoothnessCriterion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DegreeNormPower
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.PolarizationKernel
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.AdmissibleClopen
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.KernelInclusion
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.StrictlyHenselianRings
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.HomomorphismDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.MarkingsBaseChange
section
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
namespace ValuativeTestSquares

theorem exists_completion (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K] :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
      (_ : Finite (ResidueField O')) (_ : IsAdicComplete (maximalIdeal O') O') (ι : R →+* O')
      (_ : IsLocalHom ι) (j : K →+* FractionRing O'), Function.Injective ι ∧
      ∀ r, j (algebraMap R K r) = algebraMap O' _ (ι r) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨hdom, hdvr, hcpl, hirr, hfaith, hdense⟩ :=
    IsDiscreteValuationRing.adicCompletion_isDomain_isDiscreteValuationRing_isAdicComplete R ϖ hϖ
  let Rh := AdicCompletion (maximalIdeal R) R
  letI : IsDomain Rh := hdom
  letI : IsDiscreteValuationRing Rh := hdvr
  let Kh := FractionRing Rh
  let ι : R →+* Rh := algebraMap R Rh
  have hι : Function.Injective ι := fun a b h => AdicCompletion.of_injective (maximalIdeal R) R h
  have hunit : ∀ y : nonZeroDivisors R, IsUnit (((algebraMap Rh Kh).comp ι) y) := fun y =>
    IsUnit.mk0 _ (by
      rw [RingHom.comp_apply, map_ne_zero_iff _ (IsFractionRing.injective Rh Kh), map_ne_zero_iff _ hι]
      exact nonZeroDivisors.ne_zero y.2)
  let j : K →+* Kh := IsLocalization.lift (M := nonZeroDivisors R) hunit
  have hj : ∀ r : R, j (algebraMap R K r) = algebraMap Rh Kh (ι r) := fun r => IsLocalization.lift_eq hunit r
  have hmax : maximalIdeal Rh = Ideal.span {ι ϖ} := hirr.maximalIdeal_eq
  have hmaxR : maximalIdeal R = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hloc : IsLocalHom ι := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have ha' : a ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal a).mpr hna
    rw [hmaxR] at ha'
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha'
    have : ι (b * ϖ) ∈ maximalIdeal Rh := by
      rw [hmax, map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    exact (IsLocalRing.mem_maximalIdeal _).mp this ha
  have hfin : Finite (ResidueField Rh) := by
    let g : R →+* ResidueField Rh := (residue Rh).comp ι
    have hg : ∀ a ∈ maximalIdeal R, g a = 0 := by
      intro a ha
      show residue Rh (ι a) = 0
      rw [IsLocalRing.residue_eq_zero_iff, hmax]
      rw [hmaxR] at ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hsurj : Function.Surjective (Ideal.Quotient.lift (maximalIdeal R) g hg) := by
      intro q
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨c, hc⟩ := hdense 1 w
      refine ⟨Ideal.Quotient.mk _ c, ?_⟩
      rw [Ideal.Quotient.lift_mk]
      show residue Rh (ι c) = residue Rh w
      have : w - ι c ∈ maximalIdeal Rh := by rw [hmax]; simpa [pow_one] using hc
      rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      exact this
    haveI : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
    exact Finite.of_surjective _ hsurj
  exact ⟨Rh, inferInstance, hdom, hdvr, hfin, hcpl, ι, hloc, j, hι, hj⟩

end ValuativeTestSquares
end UnitaryShimuraModels
end
end
section
open IsLocalRing TopologicalSpace
noncomputable section
namespace UnitaryShimuraModels
namespace ValuativeTestSquares

theorem exists_gen {T : Type*} [TopologicalSpace T] [NoetherianSpace T] [QuasiSober T]
    (A V : Set T) (hV : IsOpen V) (hAV : A ⊆ V) (hcl : closure A ∩ V ⊆ A) (z : T) (hz : z ∈ closure A) :
    ∃ a ∈ A, a ⤳ z := by
  classical
  obtain ⟨S, hS, hSe⟩ := NoetherianSpace.exists_finset_irreducible (⟨closure A, isClosed_closure⟩ : Closeds T)
  have hcov : A ⊆ ⋃ k ∈ S, (k : Set T) := by
    intro a ha
    have : a ∈ ((S.sup id : Closeds T) : Set T) := by rw [← hSe]; exact subset_closure ha
    rw [Closeds.coe_finset_sup] at this
    simpa using this
  have hA : A = ⋃ k ∈ S, (A ∩ (k : Set T)) := by
    ext a; constructor
    · intro ha
      obtain ⟨k, hk, hak⟩ := Set.mem_iUnion₂.mp (hcov ha)
      exact Set.mem_iUnion₂.mpr ⟨k, hk, ha, hak⟩
    · intro ha
      obtain ⟨k, hk, hak⟩ := Set.mem_iUnion₂.mp ha
      exact hak.1
  rw [hA, Finset.closure_biUnion] at hz
  obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.mp hz
  have hirr : IsIrreducible (k : Set T) := hS ⟨k, hk⟩
  have hkc : IsClosed (k : Set T) := k.isClosed
  have hgen : IsGenericPoint hirr.genericPoint (k : Set T) := by
    have := hirr.isGenericPoint_genericPoint_closure
    rwa [hkc.closure_eq] at this
  have hk' : (k : Set T) ⊆ closure A := by
    have h1 : k ≤ S.sup id := Finset.le_sup (f := id) hk
    rw [← hSe] at h1
    exact h1
  obtain ⟨a, haA, hak⟩ := closure_nonempty_iff.mp ⟨z, hzk⟩
  have hzk' : z ∈ (k : Set T) := closure_minimal Set.inter_subset_right hkc hzk
  refine ⟨hirr.genericPoint, hcl ⟨hk' hgen.mem, (hgen.specializes hak).mem_open hV (hAV haA)⟩,
    hgen.specializes hzk'⟩

theorem eq_or_eq_max {R : Type*} [CommRing R] [IsLocalRing R]
    (q : Ideal R) [q.IsPrime] (hq : ringKrullDim (R ⧸ q) = 1) (p : Ideal R) [p.IsPrime] (hqp : q ≤ p) :
    p = q ∨ p = maximalIdeal R := by
  classical
  haveI : Nontrivial (R ⧸ q) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top ‹_›)
  haveI : IsLocalRing (R ⧸ q) := IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  have h1 : (maximalIdeal (R ⧸ q)).height = 1 := by
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R ⧸ q)
    rw [hq] at this
    exact_mod_cast this
  let pbar := p.map (Ideal.Quotient.mk q)
  haveI hpbar : pbar.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hqp
  have hcomap : pbar.comap (Ideal.Quotient.mk q) = p := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr hqp]
  by_cases hpm : pbar = maximalIdeal (R ⧸ q)
  · right
    have : (maximalIdeal (R ⧸ q)).comap (Ideal.Quotient.mk q) = maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    rw [← hcomap, hpm, this]
  · left
    have hlt : pbar < maximalIdeal (R ⧸ q) := lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hpbar.ne_top) hpm
    have h0 : pbar.height < (1 : ℕ) := (Ideal.height_le_iff (n := 1)).mp h1.le pbar hpbar hlt
    have h00 : pbar.height = 0 := by
      rw [Nat.cast_one] at h0
      exact ENat.lt_one_iff_eq_zero.mp h0
    have hb : pbar = ⊥ := by
      rw [Ideal.height_eq_zero_iff] at h00
      exact le_bot_iff.mp (h00.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le)
    rw [← hcomap, hb, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

theorem exists_prime_covBy_maximalIdeal {C : Type} [CommRing C] [IsNoetherianRing C] [IsLocalRing C] (p : Ideal C) [p.IsPrime]
    (hne : p ≠ maximalIdeal C) (s : C) (hs : s ∉ p) :
    ∃ q : Ideal C, q.IsPrime ∧ p ≤ q ∧ q ≠ maximalIdeal C ∧ s ∉ q ∧
      ∀ r : Ideal C, r.IsPrime → q ≤ r → r ≤ maximalIdeal C → r = q ∨ r = maximalIdeal C := by
  classical
  haveI : Nontrivial (C ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top ‹_›)
  haveI : IsLocalRing (C ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have hnf : ¬ IsField (C ⧸ p) := fun hF =>
    hne (IsLocalRing.eq_maximalIdeal (Ideal.Quotient.maximal_of_isField p hF))
  obtain ⟨qb, hqb, hsq, hdim⟩ := IsLocalRing.exists_isPrime_not_mem_ringKrullDim_quotient_eq_one hnf
    (Ideal.Quotient.mk p s) (fun h => hs (Ideal.Quotient.eq_zero_iff_mem.mp h))
  haveI := hqb
  let Q : Ideal C := qb.comap (Ideal.Quotient.mk p)
  haveI hQ : Q.IsPrime := Ideal.IsPrime.comap _
  have hpQ : p ≤ Q := fun x hx => by
    show Ideal.Quotient.mk p x ∈ qb
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact qb.zero_mem
  have hQmap : Q.map (Ideal.Quotient.mk p) = qb := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  refine ⟨Q, hQ, hpQ, ?_, hsq, ?_⟩
  · intro hQm
    have hqM : qb.IsMaximal := by
      have : Q.IsMaximal := hQm ▸ inferInstance
      rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
        this with htop | hmax
      · exact absurd (hQmap.symm.trans htop) hqb.ne_top
      · exact hQmap ▸ hmax
    letI := Ideal.Quotient.field qb
    have h0 : ringKrullDim ((C ⧸ p) ⧸ qb) = 0 := ringKrullDim_eq_zero_of_field _
    rw [h0] at hdim
    exact zero_ne_one hdim
  · intro r hr hQr hrm
    haveI := hr
    haveI : (r.map (Ideal.Quotient.mk p)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime (hpQ.trans hQr)
    have key := eq_or_eq_max qb hdim (r.map (Ideal.Quotient.mk p)) (by rw [← hQmap]; exact Ideal.map_mono hQr)
    have hback : (r.map (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk p) = r := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
        sup_eq_left.mpr (hpQ.trans hQr)]
    rcases key with h | h
    · left; rw [← hback, h]
    · right
      have : (maximalIdeal (C ⧸ p)).comap (Ideal.Quotient.mk p) = maximalIdeal C :=
        IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
      rw [← hback, h, this]

end ValuativeTestSquares
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
namespace ValuativeTestSquares

theorem asIdeal_eq_bot_of_ne_closedPoint {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : Sp O)
    (hp : p ≠ closedPoint O) : p.asIdeal = ⊥ := by
  by_contra hne
  have : p.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hne p.2
  exact hp (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal this))

theorem exists_immediate_specialisation_point {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X P : SmallScheme₄} (c : X ⟶ P)
    (π : P ⟶ Sp O) [IsLocallyNoetherian P] [CompactSpace P] (hfl : GeneralizingMap (c ≫ π).base)
    (U : Set P) (hU : IsOpen U) (hTU : Set.range c.base ⊆ U) (hcl : closure (Set.range c.base) ∩ U ⊆ Set.range c.base)
    (z : P) (hzc : z ∈ closure (Set.range c.base)) (hzT : z ∉ Set.range c.base) :
    ∃ q : PrimeSpectrum (P.presheaf.stalk z), q.asIdeal ≠ maximalIdeal _ ∧
      (P.fromSpecStalk z).base q ∈ Set.range c.base ∧ π.base ((P.fromSpecStalk z).base q) ≠ closedPoint O ∧
      ∀ r : Ideal (P.presheaf.stalk z), r.IsPrime → q.asIdeal ≤ r → r ≤ maximalIdeal _ →
        r = q.asIdeal ∨ r = maximalIdeal _ := by
  classical
  haveI : IsNoetherian P := {}
  set T := Set.range c.base with hT
  let G : Set (Sp O) := {closedPoint O}ᶜ
  have hG : IsOpen G := (IsLocalRing.isClosed_singleton_closedPoint O).isOpen_compl
  let V : Set P := U ∩ π.base ⁻¹' G
  let A : Set P := T ∩ π.base ⁻¹' G
  have hV : IsOpen V := hU.inter (hG.preimage π.continuous)
  have hAV : A ⊆ V := fun a ha => ⟨hTU ha.1, ha.2⟩
  have hcl' : closure A ∩ V ⊆ A := fun a ha =>
    ⟨hcl ⟨closure_mono Set.inter_subset_left ha.1, ha.2.1⟩, ha.2.2⟩
  let η : Sp O := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ≠ closedPoint O := fun e =>
    IsDiscreteValuationRing.not_a_field O (congrArg PrimeSpectrum.asIdeal e).symm
  have hTA : T ⊆ closure A := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨x', hx', e⟩ := hfl ((PrimeSpectrum.le_iff_specializes η ((c ≫ π).base x)).mp bot_le)
    have hA : c.base x' ∈ A := ⟨⟨x', rfl⟩, by
      show π.base (c.base x') ≠ closedPoint O
      rw [← Scheme.Hom.comp_apply, e]; exact hη⟩
    exact (hx'.map c.continuous).mem_closed isClosed_closure (subset_closure hA)
  have hzA : z ∈ closure A := closure_minimal hTA isClosed_closure hzc
  obtain ⟨a, haA, haz⟩ := exists_gen A V hV hAV hcl' z hzA
  have hr : a ∈ Set.range (P.fromSpecStalk z).base := by
    rw [Scheme.range_fromSpecStalk]; exact haz
  obtain ⟨p, rfl⟩ := hr
  have hι0 : (P.fromSpecStalk z).base (closedPoint _) = z := Scheme.fromSpecStalk_closedPoint
  have hpne : p.asIdeal ≠ maximalIdeal (P.presheaf.stalk z) := fun e => hzT (by
    have : p = closedPoint _ := PrimeSpectrum.ext e
    rw [← hι0, ← this]; exact haA.1)
  have hW : IsOpen ((P.fromSpecStalk z).base ⁻¹' V) := hV.preimage (P.fromSpecStalk z).continuous
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hps, hsW⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open (show p ∈ _ from hAV haA) hW
  haveI : p.asIdeal.IsPrime := p.2
  obtain ⟨q, hq, hpq, hqne, hsq, hcov⟩ := exists_prime_covBy_maximalIdeal p.asIdeal hpne s hps
  let qq : PrimeSpectrum (P.presheaf.stalk z) := ⟨q, hq⟩
  have hqA : (P.fromSpecStalk z).base qq ∈ A := hcl'
    ⟨(((PrimeSpectrum.le_iff_specializes p qq).mp hpq).map (P.fromSpecStalk z).continuous).mem_closed
      isClosed_closure (subset_closure haA), hsW hsq⟩
  exact ⟨qq, hqne, hqA.1, hqA.2, hcov⟩

end ValuativeTestSquares
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
namespace ValuativeTestSquares

theorem isLocalHom_of_closedPoint {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (ρ : A →+* B) (h : (spm ρ).base (closedPoint B) = closedPoint A) : IsLocalHom ρ :=
  ((IsLocalRing.local_hom_TFAE ρ).out 1 5).mpr (congrArg PrimeSpectrum.asIdeal h)

set_option maxHeartbeats 1000000 in
theorem square2 {O C : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CommRing C] [IsLocalRing C] {X P Y : SmallScheme₄} (c : X ⟶ P) (π : P ⟶ Sp O) (ι : Sp C ⟶ P) (z : P)
    (hι0 : ι.base (closedPoint C) = z) (hzT : z ∉ Set.range c.base) (hzO : π.base z = closedPoint O)
    (q : PrimeSpectrum C) (hqO : π.base (ι.base q) ≠ closedPoint O)
    (hcov : ∀ r : Ideal C, r.IsPrime → q.asIdeal ≤ r → r ≤ maximalIdeal C → r = q.asIdeal ∨ r = maximalIdeal C)
    (g : Y ⟶ Sp C) (fs : Y ⟶ X) (hfs : fs ≫ c = g ≫ ι) (xC : Y) (hxC : g.base xC = q)
    (S : ValuativeCommSq g) [IsDiscreteValuationRing S.R] [Finite (ResidueField S.R)]
    (hi₂ : S.i₂.base (closedPoint S.R) = closedPoint C) (hi₁ : Set.range S.i₁.base ⊆ closure {xC}) :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : CharZero O')
      (_ : Finite (ResidueField O')) (_ : IsAdicComplete (maximalIdeal O') O') (φ : O →+* O')
      (_ : IsLocalHom φ) (x : Sp (FractionRing O') ⟶ X) (i₂ : Sp O' ⟶ P),
      x ≫ c ≫ π = spm ((algebraMap O' _).comp φ) ∧ x ≫ c = spm (algebraMap O' _) ≫ i₂ ∧
      i₂ ≫ π = spm φ ∧ i₂.base (closedPoint O') = z := by
  classical
  let t : ↥(Sp C) := closedPoint C
  obtain ⟨O', i1, i2, i3, i4, i5, ι', i6, j, hinj, hj⟩ := exists_completion S.R S.K
  let aK : ↥(Spec (CommRingCat.of S.K)) := closedPoint S.K
  let w : ↥(Spec (CommRingCat.of S.R)) := (spm (algebraMap S.R S.K)).base aK
  have hsq : S.i₁ ≫ g = spm (algebraMap S.R S.K) ≫ S.i₂ := S.commSq.w
  have hw : S.i₂.base w = g.base (S.i₁.base aK) := by
    have := congrArg (fun φ : Spec (CommRingCat.of S.K) ⟶ _ => φ.base aK) hsq
    simp only [Scheme.Hom.comp_apply] at this
    exact this.symm
  have hxw : xC ⤳ S.i₁.base aK := specializes_iff_mem_closure.mpr (hi₁ ⟨aK, rfl⟩)
  have h1 : q ⤳ S.i₂.base w := by
    rw [hw, ← hxC]; exact hxw.map g.continuous
  have h2 : S.i₂.base w ⤳ t := by
    have := (IsLocalRing.specializes_closedPoint w).map S.i₂.continuous
    rwa [hi₂] at this
  have hcase := hcov (S.i₂.base w).asIdeal (S.i₂.base w).2 ((PrimeSpectrum.le_iff_specializes _ _).mpr h1)
    ((PrimeSpectrum.le_iff_specializes _ _).mpr h2)
  have hwq : S.i₂.base w = q := by
    rcases hcase with h | h
    · exact PrimeSpectrum.ext h
    · exfalso
      apply hzT
      have hwt : S.i₂.base w = t := PrimeSpectrum.ext h
      refine ⟨fs.base (S.i₁.base aK), ?_⟩
      rw [← Scheme.Hom.comp_apply, hfs, Scheme.Hom.comp_apply, ← hw, hwt]; exact hι0
  let ρ : O →+* S.R := (Spec.preimage (S.i₂ ≫ ι ≫ π)).hom
  have hρ : spm ρ = S.i₂ ≫ ι ≫ π := by simp [spm, ρ]
  have hρc : (spm ρ).base (closedPoint S.R) = closedPoint O := by
    rw [hρ]
    show π.base (ι.base (S.i₂.base (closedPoint S.R))) = _
    rw [hi₂, hι0]; exact hzO
  haveI hρl : IsLocalHom ρ := isLocalHom_of_closedPoint ρ hρc
  have hρinj : Function.Injective ρ := by
    have e : (spm ρ).base w = π.base (ι.base q) := by
      rw [hρ]; simp only [Scheme.Hom.comp_apply]; rw [hwq]
    have e2 : ((spm ρ).base w).asIdeal = ⊥ := asIdeal_eq_bot_of_ne_closedPoint _ (e ▸ hqO)
    have hw0 : w.asIdeal = ⊥ := by
      show Ideal.comap (algebraMap S.R S.K) (maximalIdeal S.K) = ⊥
      rw [IsLocalRing.maximalIdeal_eq_bot]
      exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective S.R S.K)
    have e3 : Ideal.comap ρ w.asIdeal = ⊥ := e2
    rw [hw0] at e3
    rw [RingHom.injective_iff_ker_eq_bot]
    exact e3
  let φ : O →+* O' := ι'.comp ρ
  have hφinj : Function.Injective φ := hinj.comp hρinj
  have e1 : j.comp (algebraMap S.R S.K) = (algebraMap O' _).comp ι' := RingHom.ext hj
  have e2 : spm j ≫ spm (algebraMap S.R S.K) = spm (algebraMap O' (FractionRing O')) ≫ spm ι' := by
    rw [specMap_comp_specMap_eq₂, specMap_comp_specMap_eq₂, e1]
  have hx : (spm j ≫ S.i₁ ≫ fs) ≫ c =
      spm (algebraMap O' (FractionRing O')) ≫ spm ι' ≫ S.i₂ ≫ ι := by
    calc (spm j ≫ S.i₁ ≫ fs) ≫ c = spm j ≫ (S.i₁ ≫ g) ≫ ι := by
          simp only [Category.assoc, hfs]
      _ = (spm j ≫ spm (algebraMap S.R S.K)) ≫ S.i₂ ≫ ι := by
          rw [hsq]; simp only [Category.assoc]
      _ = _ := by rw [e2]; simp only [Category.assoc]
  have hi : (spm ι' ≫ S.i₂ ≫ ι) ≫ π = spm φ := by
    calc (spm ι' ≫ S.i₂ ≫ ι) ≫ π = spm ι' ≫ spm ρ := by rw [hρ]; simp only [Category.assoc]
      _ = spm φ := specMap_comp_specMap_eq₂ _ _
  have hc0 : CharZero O' := charZero_of_injective_ringHom hφinj
  have hloc : IsLocalHom φ := RingHom.isLocalHom_comp ι' ρ
  have hA : (spm j ≫ S.i₁ ≫ fs) ≫ c ≫ π = spm ((algebraMap O' (FractionRing O')).comp φ) := by
    rw [← Category.assoc, hx, ← specMap_comp_specMap_eq₂ φ (algebraMap O' (FractionRing O')), ← hi]; simp only [Category.assoc]
  have hB : (spm ι' ≫ S.i₂ ≫ ι).base (closedPoint O') = z := by
    show ι.base (S.i₂.base ((spm ι').base (closedPoint O'))) = z
    rw [show (spm ι').base (closedPoint O') = closedPoint S.R from IsLocalRing.comap_closedPoint ι', hi₂]
    exact hι0
  exact ⟨O', i1, i2, i3, hc0, i4, i5, φ, hloc, spm j ≫ S.i₁ ≫ fs, spm ι' ≫ S.i₂ ≫ ι, hA, hx, hi, hB⟩

set_option maxHeartbeats 1000000 in
theorem square {O C : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CommRing C] [IsLocalRing C] [IsNoetherianRing C] [Finite (ResidueField C)]
    {X P : SmallScheme₄} (c : X ⟶ P) (π : P ⟶ Sp O) [LocallyOfFiniteType c] (ι : Sp C ⟶ P)
    (z : P) (hι0 : ι.base (closedPoint C) = z) (hzT : z ∉ Set.range c.base) (hzO : π.base z = closedPoint O)
    (q : PrimeSpectrum C) (hqne : q.asIdeal ≠ maximalIdeal C) (hqT : ι.base q ∈ Set.range c.base)
    (hqO : π.base (ι.base q) ≠ closedPoint O)
    (hcov : ∀ r : Ideal C, r.IsPrime → q.asIdeal ≤ r → r ≤ maximalIdeal C → r = q.asIdeal ∨ r = maximalIdeal C) :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : CharZero O')
      (_ : Finite (ResidueField O')) (_ : IsAdicComplete (maximalIdeal O') O') (φ : O →+* O')
      (_ : IsLocalHom φ) (x : Sp (FractionRing O') ⟶ X) (i₂ : Sp O' ⟶ P),
      x ≫ c ≫ π = spm ((algebraMap O' _).comp φ) ∧ x ≫ c = spm (algebraMap O' _) ≫ i₂ ∧
      i₂ ≫ π = spm φ ∧ i₂.base (closedPoint O') = z := by
  classical
  obtain ⟨x₀, hx₀⟩ := hqT
  obtain ⟨xC, hxC1, hxC2⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := ι) x₀ (q : ↥(Sp C)) hx₀
  let t : ↥(Sp C) := closedPoint C
  have ht : IsClosed ({t} : Set ↥(Sp C)) := IsLocalRing.isClosed_singleton_closedPoint C
  have hqt : q ⤳ t := IsLocalRing.specializes_closedPoint q
  have hqt' : q ≠ t := fun e => hqne (congrArg PrimeSpectrum.asIdeal e)
  have hfinC : ∀ (m : Ideal C) [m.IsMaximal], Finite (C ⧸ m) := fun m _ => by
    rw [IsLocalRing.eq_maximalIdeal ‹m.IsMaximal›]; exact ‹Finite (ResidueField C)›
  obtain ⟨S, hR, hfinR, hi₂, hi₁⟩ :=
    exists_valuativeCommSq_isDiscreteValuationRing_finite_residueField_of_specializes hfinC
      (pullback.snd c ι) xC t ht (by rw [hxC2]; exact hqt) (by rw [hxC2]; exact hqt')
      (by rw [hxC2]; exact fun p hp h1 h2 => hcov p hp h1 h2)
  haveI := hR
  haveI := hfinR
  exact square2 c π ι z hι0 hzT hzO q hqO hcov (pullback.snd c ι) (pullback.fst c ι) pullback.condition
    xC hxC2 S hi₂ hi₁

end ValuativeTestSquares
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
namespace ValuativeTestSquares

theorem range_closed_in {X M P : SmallScheme₄} (h : X ⟶ M) (j : M ⟶ P) [IsFinite h] [IsImmersion j] :
    Set.range (h ≫ j).base ⊆ (j.coborderRange : Set P) ∧
      closure (Set.range (h ≫ j).base) ∩ (j.coborderRange : Set P) ⊆ Set.range (h ≫ j).base := by
  set T := Set.range (h ≫ j).base
  let c' := h ≫ j.liftCoborder
  have hc'j : c' ≫ j.coborderRange.ι = h ≫ j := by simp [c', Scheme.Hom.liftCoborder_ι]
  have hT : T = j.coborderRange.ι.base '' Set.range c'.base := by
    rw [← Set.range_comp]; show Set.range (h ≫ j).base = _; rw [← hc'j]; rfl
  have hTU : T ⊆ (j.coborderRange : Set P) := by
    rw [hT, ← Scheme.Opens.range_ι]; exact Set.image_subset_range _ _
  have hcl : IsClosed (Set.range c'.base) := by
    rw [← Set.image_univ]; exact c'.isClosedMap _ isClosed_univ
  refine ⟨hTU, ?_⟩
  rintro z ⟨hz, hzU⟩
  rw [← Scheme.Opens.range_ι] at hzU
  obtain ⟨z', rfl⟩ := hzU
  have : z' ∈ closure (j.coborderRange.ι.base ⁻¹' T) :=
    j.coborderRange.ι.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hz
  rw [hT, Set.preimage_image_eq _ j.coborderRange.ι.isOpenEmbedding.injective,
    hcl.closure_eq] at this
  rw [hT]; exact ⟨z', this, rfl⟩

theorem closedPoint_of_closed {O : Type} [CommRing O] [IsLocalRing O] {P : SmallScheme₄} (π : P ⟶ Sp O) [IsProper π]
    (z : P) (hz : IsClosed {z}) : π.base z = closedPoint O := by
  have h := π.isClosedMap _ hz
  rw [Set.image_singleton] at h
  exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp h))

set_option backward.isDefEq.respectTransparency.types false in
theorem core {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [Finite (ResidueField O)] {X P : SmallScheme₄} (c : X ⟶ P) (π : P ⟶ Sp O) [LocallyOfFiniteType c]
    [IsProper π] [IsLocallyNoetherian P] [CompactSpace P]
    (hfl : GeneralizingMap (c ≫ π).base) (U : Set P) (hU : IsOpen U) (hTU : Set.range c.base ⊆ U)
    (hcl : closure (Set.range c.base) ∩ U ⊆ Set.range c.base) (z : P)
    (hzc : z ∈ closure (Set.range c.base)) (hzT : z ∉ Set.range c.base) (hzcl : IsClosed {z}) :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : CharZero O')
      (_ : Finite (ResidueField O')) (_ : IsAdicComplete (maximalIdeal O') O') (φ : O →+* O')
      (_ : IsLocalHom φ) (x : Sp (FractionRing O') ⟶ X) (i₂ : Sp O' ⟶ P),
      x ≫ c ≫ π = spm ((algebraMap O' _).comp φ) ∧ x ≫ c = spm (algebraMap O' _) ≫ i₂ ∧
      i₂ ≫ π = spm φ ∧ i₂.base (closedPoint O') = z := by
  have hzO := closedPoint_of_closed π z hzcl
  obtain ⟨q, hqne, hqT, hqO, hcov⟩ := exists_immediate_specialisation_point c π hfl U hU hTU hcl z hzc hzT
  haveI hfin : Finite (ResidueField (P.presheaf.stalk z)) :=
    finite_residueField_stalk_of_isClosed_of_locallyOfFiniteType π z hzcl hzO
  haveI hl : IsLocalRing ↑(P.presheaf.stalk z) := inferInstance
  haveI hn : IsNoetherianRing ↑(P.presheaf.stalk z) := inferInstance
  exact @square O ↑(P.presheaf.stalk z) _ _ _ _ inferInstance hl hn hfin X P c π _ (P.fromSpecStalk z) z
    Scheme.fromSpecStalk_closedPoint hzT hzO q hqne hqT hqO hcov

theorem existsDvrAtClosurePoint_holds : ExistsDvrAtClosurePoint := by
  intro O _ _ _ _ _ X f m M h j hh hj hjq e hfl z hzc hzT hzcl
  haveI : IsLocallyNoetherian (PP O m) := LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π O m)
  haveI : CompactSpace (PP O m) := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := ProjSpace.π O m) _ isOpen_univ isCompact_univ⟩
  haveI : LocallyOfFiniteType (h ≫ j) := inferInstance
  have hf' : (h ≫ j) ≫ ProjSpace.π O m = f := by rw [Category.assoc]; exact e
  obtain ⟨hTU, hcl⟩ := range_closed_in h j
  have hgen : GeneralizingMap ((h ≫ j) ≫ ProjSpace.π O m).base := by
    rw [hf']; exact Flat.generalizingMap f
  obtain ⟨O', i1, i2, i3, i4, i5, i6, φ, i7, x, i₂, a, b, c, d⟩ :=
    core (h ≫ j) (ProjSpace.π O m) hgen _ j.coborderRange.isOpen hTU hcl z hzc hzT hzcl
  rw [hf'] at a
  exact ⟨O', i1, i2, i3, i4, i5, i6, φ, i7, x, i₂, a, b, c, d⟩

end ValuativeTestSquares

theorem val_holds₂ : UnitaryShimuraModels.Val := ValuativeTestSquares.Val_of (ValuativeTestSquares.ClosedRng_of ValuativeTestSquares.existsDvrAtClosurePoint_holds)

end UnitaryShimuraModels
end
end
section
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationLifting

theorem exists_prime_not_mem {B : Type} [CommRing B] [IsDomain B] [IsNoetherianRing B] (m : Ideal B)
    [hm : m.IsPrime] (a : B) (ha0 : a ≠ 0) (ham : a ∈ m)
    (hmin : m ∉ (Ideal.span {a}).minimalPrimes) :
    ∃ r : Ideal B, r.IsPrime ∧ r ≤ m ∧ r ≠ ⊥ ∧ a ∉ r := by
  classical
  have hfin := (Ideal.span {a}).finite_minimalPrimes_of_isNoetherianRing B
  have hspan : Ideal.span {a} ≤ m := (Ideal.span_singleton_le_iff_mem m).mpr ham
  have hnot : ¬ ∃ q ∈ hfin.toFinset, m ≤ id q := by
    rintro ⟨q, hq, hmq⟩
    have hq' : q ∈ (Ideal.span {a}).minimalPrimes := hfin.mem_toFinset.mp hq
    have : m = q := le_antisymm hmq (hq'.2 ⟨hm, hspan⟩ hmq)
    exact hmin (this ▸ hq')
  have hsub : ¬ ((m : Set B) ⊆ ⋃ i ∈ (↑hfin.toFinset : Set (Ideal B)), id i) := by
    intro h
    exact hnot ((Ideal.subset_union_prime ⊥ ⊥ (fun q hq _ _ =>
      (hfin.mem_toFinset.mp hq).1.1)).mp h)
  obtain ⟨x, hxm, hx⟩ := Set.not_subset.mp hsub
  have hxq : ∀ q ∈ (Ideal.span {a}).minimalPrimes, x ∉ q := fun q hq hxq =>
    hx (Set.mem_biUnion (by simpa using hq) hxq)
  obtain ⟨q0, hq0, -⟩ := Ideal.exists_minimalPrimes_le hspan
  have hx0 : x ≠ 0 := fun h => hxq q0 hq0 (h ▸ q0.zero_mem)
  obtain ⟨r, hr, hrm⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem m).mpr hxm)
  have hrp : r.IsPrime := hr.1.1
  have hxr : x ∈ r := hr.1.2 (Ideal.mem_span_singleton_self x)
  refine ⟨r, hrp, hrm, fun h => hx0 (by simpa [h] using hxr), fun har => ?_⟩
  obtain ⟨q, hq, hqr⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem r).mpr har)
  have hqp : q.IsPrime := hq.1.1
  have hqne : ⊥ < q := bot_lt_iff_ne_bot.mpr fun h => ha0 (by
    have : a ∈ q := hq.1.2 (Ideal.mem_span_singleton_self a)
    simpa [h] using this)
  have hqlt : q < r := lt_of_le_of_ne hqr fun h => hxq q hq (h ▸ hxr)
  have h1 : r.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ r hr
  have : (⊥ : Ideal B).IsPrime := Ideal.isPrime_bot
  have : r.FiniteHeight := ⟨Or.inr (ne_top_of_le_ne_top (by simp) h1)⟩
  have : q.FiniteHeight := ⟨Or.inr (ne_top_of_le_ne_top
    (ne_top_of_le_ne_top (by simp) h1) (Ideal.height_mono hqr))⟩
  have h2 := Ideal.height_strict_mono_of_isPrime hqlt
  have h3 := Ideal.height_strict_mono_of_isPrime hqne
  have h4 : (1 : ℕ∞) ≤ q.height := Order.one_le_iff_pos.mpr (lt_of_le_of_lt zero_le h3)
  have h5 : q.height < 1 := lt_of_lt_of_le h2 h1
  exact absurd h5 (not_lt.mpr h4)

theorem isAlgebraic_of_mul {O B : Type} [CommRing O] [IsDomain O] [CommRing B] [IsDomain B]
    [Algebra O B] {r x : B} (hr0 : r ≠ 0) (hr : IsAlgebraic O r) (hrx : IsAlgebraic O (r * x)) :
    IsAlgebraic O x := by
  let L := FractionRing B
  have hinj : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have h1 : IsAlgebraic O (algebraMap B L r) := (isAlgebraic_algebraMap_iff hinj).mpr hr
  have h2 : IsAlgebraic O (algebraMap B L (r * x)) := (isAlgebraic_algebraMap_iff hinj).mpr hrx
  have hr0' : algebraMap B L r ≠ 0 := fun h => hr0 (hinj (by simpa using h))
  have h3 : algebraMap B L x = algebraMap B L (r * x) * (algebraMap B L r)⁻¹ := by
    rw [map_mul, mul_comm (algebraMap B L r), mul_assoc, mul_inv_cancel₀ hr0', mul_one]
  exact (isAlgebraic_algebraMap_iff hinj).mp (h3 ▸ h2.mul h1.inv)

theorem isAlgebraic_of_isolated {O B : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing B] [IsDomain B] [Algebra O B] [Algebra.FiniteType O B]
    (hinj : Function.Injective (algebraMap O B)) (ϖ : O) (hϖ : Irreducible ϖ)
    (m : Ideal B) [hm : m.IsMaximal] (hmin : m ∈ (Ideal.span {algebraMap O B ϖ}).minimalPrimes) :
    Algebra.IsAlgebraic O B := by
  classical
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have hϖm : algebraMap O B ϖ ∈ m := hmin.1.2 (Ideal.mem_span_singleton_self _)
  have hfin := (Ideal.span {algebraMap O B ϖ}).finite_minimalPrimes_of_isNoetherianRing B
  let q : PrimeSpectrum B := ⟨m, hm.isPrime⟩
  have hcomap : ∀ r : PrimeSpectrum B, PrimeSpectrum.comap (algebraMap O B) r =
      PrimeSpectrum.comap (algebraMap O B) q → algebraMap O B ϖ ∈ r.asIdeal := by
    intro r hr
    have : ϖ ∈ (PrimeSpectrum.comap (algebraMap O B) r).asIdeal := by rw [hr]; exact hϖm
    exact this
  have hopen : IsOpen (X := PrimeSpectrum.comap (algebraMap O B) ⁻¹'
      {PrimeSpectrum.comap (algebraMap O B) q}) {⟨q, rfl⟩} := by
    let T : Set (PrimeSpectrum B) := ⋃ p ∈ (Ideal.span {algebraMap O B ϖ}).minimalPrimes \ {m},
      PrimeSpectrum.zeroLocus (p : Set B)
    have hT : IsClosed T := (hfin.subset Set.sdiff_subset).isClosed_biUnion
      fun p _ => PrimeSpectrum.isClosed_zeroLocus _
    refine isOpen_induced_iff.mpr ⟨Tᶜ, hT.isOpen_compl, ?_⟩
    ext ⟨r, hr⟩
    constructor
    · intro hrT
      obtain ⟨p, hp, hpr⟩ := Ideal.exists_minimalPrimes_le
        ((Ideal.span_singleton_le_iff_mem r.asIdeal).mpr (hcomap r hr))
      by_cases hpm : p = m
      · have := hm.eq_of_le r.2.ne_top (hpm ▸ hpr)
        exact Subtype.ext (PrimeSpectrum.ext this.symm)
      · exact absurd (Set.mem_biUnion (s := (Ideal.span {algebraMap O B ϖ}).minimalPrimes \ {m})
          (x := p) ⟨hp, hpm⟩ hpr) hrT
    · intro h hqT
      have hrq : r = q := congrArg Subtype.val h
      have hqT' : q ∈ T := hrq ▸ (show r ∈ T from hqT)
      obtain ⟨p, ⟨hp, hpm⟩, hpq⟩ := Set.mem_iUnion₂.mp hqT'
      exact hpm (le_antisymm (show p ≤ m from hpq) (hmin.2 hp.1 (show p ≤ m from hpq)))
  have : Algebra.QuasiFiniteAt O m := Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber q hopen
  obtain ⟨r, hrm, hr⟩ := Algebra.zariskisMainProperty_iff'.mp
    (Algebra.ZariskisMainProperty.of_finiteType (R := O) m)
  have hr0 : r ≠ 0 := fun h => hrm (h ▸ m.zero_mem)
  have hrI : IsIntegral O r := by
    obtain ⟨n, hn⟩ := hr r
    rw [← pow_succ] at hn
    exact (IsIntegral.pow_iff (by simp)).mp hn
  refine ⟨fun x => ?_⟩
  obtain ⟨n, hn⟩ := hr x
  exact isAlgebraic_of_mul (pow_ne_zero n hr0) (hrI.pow n).isAlgebraic hn.isAlgebraic

end SpecialisationLifting
end UnitaryShimuraModels
end
end
section
open IsLocalRing Polynomial
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationLifting

section
variable {O Ω : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
  [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
  (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι]

theorem residue_isAlgebraic (hι : 𝒪.subtype.comp ι = algebraMap O Ω) (z : ResidueField 𝒪) :
    ∃ p : (ResidueField O)[X], p ≠ 0 ∧ p.eval₂ (ResidueField.map ι) z = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨y, rfl⟩ := residue_surjective z
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := O) (y : Ω)
  have hC : ¬ IsUnit (C ϖ : O[X]) := fun h => hϖ.not_isUnit (Polynomial.isUnit_C.mp h)
  obtain ⟨n, p', hdvd, rfl⟩ := WfDvdMonoid.max_power_factor' hp0 hC
  have hinj : Function.Injective (algebraMap O Ω) := FaithfulSMul.algebraMap_injective O Ω
  have hϖ0 : algebraMap O Ω ϖ ≠ 0 := fun h => hϖ.ne_zero (hinj (by simpa using h))
  have hp' : aeval (y : Ω) p' = 0 := by
    simpa [hϖ0] using hp
  have hy : p'.eval₂ ι y = 0 := by
    apply Subtype.val_injective
    have : 𝒪.subtype (p'.eval₂ ι y) = 0 := by
      rw [Polynomial.hom_eval₂, hι]
      exact hp'
    exact this
  refine ⟨p'.map (residue O), fun h => hdvd ?_, ?_⟩
  · rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have : residue O (p'.coeff i) = 0 := by
      rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]
    have hm : p'.coeff i ∈ maximalIdeal O := (residue_eq_zero_iff _).mp this
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ] at hm
    exact Ideal.mem_span_singleton.mp hm
  · rw [Polynomial.eval₂_map]
    have hcomp : (ResidueField.map ι).comp (residue O) = (residue 𝒪).comp ι := by
      ext a; rfl
    rw [hcomp, ← Polynomial.hom_eval₂, hy, map_zero]

theorem ker_isMaximal (hι : 𝒪.subtype.comp ι = algebraMap O Ω) {B : Type} [CommRing B] [Algebra O B]
    (f : B →+* ResidueField 𝒪) (hf : f.comp (algebraMap O B) = (residue 𝒪).comp ι) :
    (RingHom.ker f).IsMaximal := by
  let _ : Algebra (ResidueField O) (ResidueField 𝒪) := (ResidueField.map ι).toAlgebra
  have halg : Algebra.IsAlgebraic (ResidueField O) (ResidueField 𝒪) := ⟨fun z => by
    obtain ⟨p, h0, h⟩ := residue_isAlgebraic 𝒪 ι hι z
    exact ⟨p, h0, h⟩⟩
  have hint : Algebra.IsIntegral (ResidueField O) (ResidueField 𝒪) := inferInstance
  let S : Subalgebra (ResidueField O) (ResidueField 𝒪) :=
    { f.range with
      algebraMap_mem' := fun c => by
        obtain ⟨a, rfl⟩ := residue_surjective c
        exact ⟨algebraMap O B a, RingHom.congr_fun hf a⟩ }
  have hS : Algebra.IsIntegral (ResidueField O) S :=
    Algebra.IsIntegral.of_injective S.val Subtype.val_injective
  have hF : IsField S := isField_of_isIntegral_of_isField' (Field.toIsField (ResidueField O))
  let _ := hF.toField
  let g : B →+* S := f.codRestrict S.toSubring (fun x => ⟨x, rfl⟩)
  have hg : Function.Surjective g := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have hk : RingHom.ker f = RingHom.ker g := by
    ext x
    simp only [RingHom.mem_ker]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [hk]
  exact RingHom.ker_isMaximal_of_surjective g hg
end

theorem genDense : GenDense := by
  intro O Ω _ _ _ _ _ _ _ _ _ 𝒪 ι _ hι A _ _ _ χ hχ 𝔭 h𝔭 hle hc
  have hN : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing O A
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let S : Set (Ideal A) := {q | q.IsPrime ∧ q ≤ RingHom.ker χ ∧ q.comap (algebraMap O A) = ⊥}
  obtain ⟨P, ⟨hPp, hPle, hPc⟩, hPmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A) S ⟨𝔭, h𝔭, hle, hc⟩
  refine ⟨P, hPp, hPle, hPc, ?_⟩
  let f : A ⧸ P →+* ResidueField 𝒪 := Ideal.Quotient.lift P χ (fun a ha => hPle ha)
  have hf : f.comp (algebraMap O (A ⧸ P)) = (residue 𝒪).comp ι := by
    ext a
    exact RingHom.congr_fun hχ a
  have hinj : Function.Injective (algebraMap O (A ⧸ P)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [IsScalarTower.algebraMap_apply O A (A ⧸ P), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at ha
    have : a ∈ Ideal.comap (algebraMap O A) P := ha
    rwa [hPc, Ideal.mem_bot] at this
  have hmax := ker_isMaximal 𝒪 ι hι f hf
  have hϖ0 : algebraMap O (A ⧸ P) ϖ ≠ 0 := fun h => hϖ.ne_zero (hinj (by simpa using h))
  have hϖk : algebraMap O (A ⧸ P) ϖ ∈ RingHom.ker f := by
    rw [RingHom.mem_ker]
    have h1 : f (algebraMap O (A ⧸ P) ϖ) = residue 𝒪 (ι ϖ) := RingHom.congr_fun hf ϖ
    rw [h1, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    exact fun h => hϖ.not_isUnit (isUnit_of_map_unit ι ϖ h)
  refine isAlgebraic_of_isolated hinj ϖ hϖ (RingHom.ker f) ?_
  by_contra hmin
  have : IsNoetherianRing (A ⧸ P) := inferInstance
  obtain ⟨r, hrp, hrm, hr0, hrϖ⟩ := exists_prime_not_mem (RingHom.ker f) _ hϖ0 hϖk hmin
  have hJ : r.comap (algebraMap O (A ⧸ P)) = ⊥ := by
    by_contra hne
    have hJp : (r.comap (algebraMap O (A ⧸ P))).IsPrime := Ideal.comap_isPrime _ _
    have hJm := hJp.isMaximal hne
    have : ϖ ∈ r.comap (algebraMap O (A ⧸ P)) := by
      rw [IsLocalRing.eq_maximalIdeal hJm]
      exact (mem_maximalIdeal _).mpr hϖ.not_isUnit
    exact hrϖ this
  have hmem : r.comap (Ideal.Quotient.mk P) ∈ S := by
    refine ⟨Ideal.comap_isPrime _ _, fun a ha => ?_, ?_⟩
    · exact hrm ha
    · rw [Ideal.comap_comap]
      exact hJ
  refine hPmax _ hmem (lt_of_le_of_ne (fun a ha => ?_) fun h => hr0 ?_)
  · have : Ideal.Quotient.mk P a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    show Ideal.Quotient.mk P a ∈ r
    rw [this]; exact r.zero_mem
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ r.comap (Ideal.Quotient.mk P) := hx
    rw [← h] at ha
    exact (Ideal.mem_bot).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr ha)

end SpecialisationLifting

theorem specL_holds : SpecialPointIsReduction := specialPointIsReduction_of_genDense SpecialisationLifting.genDense

end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

theorem isAffineHom_of_cover {Z W : Scheme.{0}} (φ : Z ⟶ W) [UniversallyClosed φ] {ι : Type}
    (U : ι → W.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hpre : ∀ i, IsAffineOpen (φ ⁻¹ᵁ U i))
    (hcov : ⨆ i, φ ⁻¹ᵁ U i = ⊤) : IsAffineHom φ := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  by_cases hx : ∃ i, x ∈ U i
  · obtain ⟨i, hi⟩ := hx
    exact ⟨U i, hi, hU i, hpre i⟩
  · push Not at hx
    have hcl : IsClosed (Set.range φ.base) := φ.isClosedMap.isClosed_range
    have hxr : x ∉ Set.range φ.base := by
      rintro ⟨z, rfl⟩
      have : z ∈ (⨆ i, φ ⁻¹ᵁ U i) := by rw [hcov]; trivial
      rw [TopologicalSpace.Opens.mem_iSup] at this
      obtain ⟨i, hi⟩ := this
      exact hx i hi
    obtain ⟨V, hVa, hxV, hV⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens)
      (show x ∈ (⟨_, hcl.isOpen_compl⟩ : W.Opens) from hxr)
    refine ⟨V, hxV, hVa, ?_⟩
    have : φ ⁻¹ᵁ V = ⊥ := by
      exact le_bot_iff.mp fun z hz => absurd ⟨z, rfl⟩ (hV hz)
    rw [this]
    exact isAffineOpen_bot _

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading
attribute [local instance] MvPolynomial.gradedAlgebra

def ProjMap : Prop := ∀ (k : Type) [Field k] (X Z : SmallScheme₄) (h : Z ⟶ Sp k) (b : Z ⟶ X) (ω : Coc X) (n N : ℕ)
  (σ : Fin (N + 1) → ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i)), (∀ α, ω.Sec b n (σ α)) → ⨆ α, ω.nz b (σ α) = ⊤ →
  ∃ φ : Z ⟶ PP k N, φ ≫ ProjSpace.π k N = h ∧
    ∀ α, φ ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X α) =
      ω.nz b (σ α)

theorem sec_pow {X Y : SmallScheme₄} (ω : Coc X) (a : Y ⟶ X) {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)}
    (hs : ω.Sec a m s) (n : ℕ) : ω.Sec a (m * n) (fun i => s i ^ n) := by
  intro i j
  simp only [map_pow, hs i j, mul_pow, pow_mul]

theorem nz_pow {X Y : SmallScheme₄} (ω : Coc X) (a : Y ⟶ X) (s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)) {n : ℕ} (hn : 0 < n) :
    ω.nz a (fun i => s i ^ n) = ω.nz a s := by
  simp only [Coc.nz, Scheme.basicOpen_pow _ _ hn]

theorem X_mem_homogeneousSubmodule_one {k : Type} [Field k] {N : ℕ} (α : Fin (N + 1)) :
    (MvPolynomial.X α : MvPolynomial (Fin (N + 1)) k) ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 1 :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X k α)

theorem part2 (hPM : ProjMap) (k : Type) [Field k] (X Z : SmallScheme₄) (h : Z ⟶ Sp k) [IsProper h] (b : Z ⟶ X)
    (ω : Coc X) (m : ℕ) (s : ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i)) (hA : ω.Ample b) (hm : 0 < m)
    (hs : ω.Sec b m s) : IsAffineOpen (ω.nz b s) := by
  obtain ⟨m0, r, sl, hm0, hsec, isAffineOpen_coverInter, hcov⟩ := hA
  let σ : Fin (r + 1) → ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i) :=
    Fin.lastCases (fun i => s i ^ m0) (fun l i => sl l i ^ m)
  have hσl : ω.nz b (σ (Fin.last r)) = ω.nz b s := by
    simp only [σ, Fin.lastCases_last]; exact nz_pow ω b s hm0
  have hσc : ∀ l, ω.nz b (σ (Fin.castSucc l)) = ω.nz b (sl l) := by
    intro l; simp only [σ, Fin.lastCases_castSucc]; exact nz_pow ω b _ hm
  have hsecσ : ∀ α, ω.Sec b (m0 * m) (σ α) := by
    intro α
    induction α using Fin.lastCases with
    | last => simp only [σ, Fin.lastCases_last]; rw [mul_comm]; exact sec_pow ω b hs m0
    | cast l => simp only [σ, Fin.lastCases_castSucc]; exact sec_pow ω b (hsec l) m
  have hcovσ : ⨆ α, ω.nz b (σ α) = ⊤ := by
    rw [eq_top_iff, ← hcov]
    exact iSup_le fun l => le_iSup_of_le (Fin.castSucc l) (hσc l).ge
  obtain ⟨φ, hφ, hpre⟩ := hPM k X Z h b ω (m0 * m) r σ hsecσ hcovσ
  have : UniversallyClosed (φ ≫ ProjSpace.π k r) := hφ ▸ inferInstance
  have : UniversallyClosed φ := .of_comp_of_isSeparated φ (ProjSpace.π k r)
  have : IsAffineHom φ := isAffineHom_of_cover φ
    (fun l : Fin r => Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k)
      (MvPolynomial.X (Fin.castSucc l)))
    (fun l => Proj.isAffineOpen_basicOpen _ _ (X_mem_homogeneousSubmodule_one _) one_pos)
    (fun l => by rw [hpre, hσc]; exact isAffineOpen_coverInter l)
    (by simp only [hpre, hσc]; exact hcov)
  have := (Proj.isAffineOpen_basicOpen _ _ (X_mem_homogeneousSubmodule_one (k := k) (Fin.last r)) one_pos).preimage φ
  rwa [hpre, hσl] at this

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules Scheme.Modules.GlueOfCocycle
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Z : SmallScheme₄} (ω : Coc X) (b : Z ⟶ X)

theorem le_nz {n : ℕ} {s : ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i)} (hs : ω.Sec b n s) (V : Z.Opens)
    (hfr : ∀ W : Z.Opens, W ≤ V → Function.Surjective fun g : Γ(Z, W) =>
      g • ((glueOfCocycle (pullbackPowerUnitCocycle ω b n)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (gluedSection ω b s hs))) :
    V ≤ ω.nz b s := by
  intro z hz
  have hz' : z ∈ ⨆ i, b ⁻¹ᵁ ω.U i := by rw [cov_pre]; trivial
  rw [TopologicalSpace.Opens.mem_iSup] at hz'
  obtain ⟨i, hi⟩ := hz'
  obtain ⟨g, hg⟩ := hfr (V ⊓ b ⁻¹ᵁ ω.U i) inf_le_left
    ((glueOfCocycle (pullbackPowerUnitCocycle ω b n)).presheaf.map (homOfLE (inf_le_right : V ⊓ b ⁻¹ᵁ ω.U i ≤ b ⁻¹ᵁ ω.U i)).op
      (glueFrame (pullbackPowerUnitCocycle ω b n) i))
  have h := congrArg (glueComponent (pullbackPowerUnitCocycle ω b n) (V ⊓ b ⁻¹ᵁ ω.U i) i) hg
  simp only at h
  rw [glueComponent_smul, comp_res, glueComponent_map, glueComponent_glueFrame_self, map_one] at h
  have hu := isUnit_iff_exists_inv'.mpr ⟨_, h⟩
  have e := Z.basicOpen_of_isUnit hu
  erw [Scheme.basicOpen_res] at e
  have hm : z ∈ (V ⊓ b ⁻¹ᵁ ω.U i) ⊓ b ⁻¹ᵁ ω.U i := ⟨⟨hz, hi⟩, hi⟩
  rw [← e] at hm
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hm.2⟩

theorem projMap_holds : ProjMap := by
  intro k _ X Z h b ω n N σ hσ hcov
  obtain ⟨𝔓, h𝔓σ, hle⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top h
    (glueOfCocycle (pullbackPowerUnitCocycle ω b n)) N (fun α => gluedSection ω b (σ α) (hσ α)) (fun α => ω.nz b (σ α)) hcov
    (fun α V hV => ⟨frame_inj ω b (hσ α) V hV, frame_surj ω b (hσ α) V hV⟩)
  refine ⟨𝔓.toProj, 𝔓.toProj_π, fun α => le_antisymm ?_ (hle α)⟩
  apply le_nz ω b (hσ α)
  intro W hW
  have := (𝔓.frame α W hW).2
  rw [h𝔓σ] at this
  exact this

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

def Spread : Prop :=
  ∀ (R K Ω : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω]
    (σ : K →+* Ω) (X S Y : SmallScheme₄) (f : X ⟶ Sp R) [Flat f] [QuasiCompact f] [IsSeparated f] [LocallyOfFiniteType f]
    (fS : S ⟶ Sp K) [IsProper fS] (j : S ⟶ X) (g : Y ⟶ Sp Ω) (a : Y ⟶ X) (ω : Coc X),
    IsPullback j fS f (spm (algebraMap R K)) → IsPullback a g f (spm (σ.comp (algebraMap R K))) → ω.Ample a →
    ∃ r : R, r ≠ 0 ∧ ∀ (k : Type) [Field k] (ρ : R →+* k), ρ r ≠ 0 →
      ∀ (Z : SmallScheme₄) (h : Z ⟶ Sp k) (b : Z ⟶ X), IsPullback b h f (spm ρ) → ω.Ample b

end UnitaryShimuraModels.AmpleSpreading

namespace UnitaryShimuraModels
theorem ampleSpread_of_spread (hS : AmpleSpreading.Spread) : AmpleSpread :=
  ⟨hS, fun k _ X Z h _ b ω m s _ hA hm hs => AmpleSpreading.part2 AmpleSpreading.projMap_holds k X Z h b ω m s hA hm hs⟩
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

def SpreadOpen : Prop :=
  ∀ (R K Ω : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω]
    (σ : K →+* Ω) (X S Y : SmallScheme₄) (f : X ⟶ Sp R) [Flat f] [QuasiCompact f] [IsSeparated f] [LocallyOfFiniteType f]
    (fS : S ⟶ Sp K) [IsProper fS] (j : S ⟶ X) (g : Y ⟶ Sp Ω) (a : Y ⟶ X) (ω : Coc X),
    IsPullback j fS f (spm (algebraMap R K)) → IsPullback a g f (spm (σ.comp (algebraMap R K))) → ω.Ample a →
    ∃ r : R, r ≠ 0 ∧ ω.Ample (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r : (Sp R).Opens)).ι

theorem mem_basicOpen {R k : Type} [CommRing R] [Field k] (ρ : R →+* k) (r : R) (hr : ρ r ≠ 0)
    (p : Sp k) : (spm ρ).base p ∈ (PrimeSpectrum.basicOpen r : (Sp R).Opens) := by
  have hp : (p : PrimeSpectrum k).asIdeal = ⊥ :=
    @Ideal.eq_bot_of_prime k _ (p : PrimeSpectrum k).asIdeal (p : PrimeSpectrum k).isPrime
  change r ∉ Ideal.comap ρ p.asIdeal
  rw [hp, Ideal.mem_comap, Ideal.mem_bot]
  exact hr

theorem spread_of_open (hO : SpreadOpen) : Spread := by
  intro R K Ω _ _ _ _ _ _ σ X S Y f _ _ _ _ fS _ j g a ω hj ha hA
  obtain ⟨r, hr, hAr⟩ := hO R K Ω σ X S Y f fS j g a ω hj ha hA
  refine ⟨r, hr, fun k _ ρ hρ Z h b hb => ?_⟩
  have hrange : Set.range b.base ⊆ Set.range (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r : (Sp R).Opens)).ι.base := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show f.base (b.base z) ∈ (PrimeSpectrum.basicOpen r : (Sp R).Opens)
    rw [← Scheme.Hom.comp_apply, hb.w, Scheme.Hom.comp_apply]
    exact mem_basicOpen ρ r hρ _
  have hfac := IsOpenImmersion.lift_fac _ _ hrange
  have hbA : IsAffineHom b := MorphismProperty.of_isPullback (P := @IsAffineHom) hb.flip inferInstance
  have : IsAffineHom (IsOpenImmersion.lift _ _ hrange) := ⟨fun V hV => by
    have := (hV.image_of_isOpenImmersion (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r : (Sp R).Opens)).ι).preimage b
    rwa [← hfac, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq] at this⟩
  rw [← hfac]
  exact ample_comp ω _ _ hAr

def Descend : Prop :=
  ∀ (R K Ω : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω]
    (σ : K →+* Ω) (X S Y : SmallScheme₄) (f : X ⟶ Sp R) [Flat f] [QuasiCompact f] [IsSeparated f] [LocallyOfFiniteType f]
    (fS : S ⟶ Sp K) [IsProper fS] (j : S ⟶ X) (g : Y ⟶ Sp Ω) (a : Y ⟶ X) (ω : Coc X),
    IsPullback j fS f (spm (algebraMap R K)) → IsPullback a g f (spm (σ.comp (algebraMap R K))) → ω.Ample a →
    ω.Ample j

def SpreadK : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (X S : SmallScheme₄) (f : X ⟶ Sp R) [Flat f] [QuasiCompact f] [IsSeparated f] [LocallyOfFiniteType f]
    (fS : S ⟶ Sp K) [IsProper fS] (j : S ⟶ X) (ω : Coc X),
    IsPullback j fS f (spm (algebraMap R K)) → ω.Ample j →
    ∃ r : R, r ≠ 0 ∧ ω.Ample (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r : (Sp R).Opens)).ι

theorem spreadOpen_of (hD : Descend) (hK : SpreadK) : SpreadOpen :=
  fun R K Ω _ _ _ _ _ _ σ X S Y f _ _ _ _ fS _ j g a ω hj ha hA =>
    hK R K X S f fS j ω hj (hD R K Ω σ X S Y f fS j g a ω hj ha hA)

end UnitaryShimuraModels.AmpleSpreading

namespace UnitaryShimuraModels
theorem ampleSpread_of_spreadOpen (hO : AmpleSpreading.SpreadOpen) : AmpleSpread := ampleSpread_of_spread (AmpleSpreading.spread_of_open hO)
theorem ampleSpread_of_descend_of_spreadK (hD : AmpleSpreading.Descend) (hK : AmpleSpreading.SpreadK) : AmpleSpread :=
  ampleSpread_of_spreadOpen (AmpleSpreading.spreadOpen_of hD hK)
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

abbrev BasicOpenPreimage {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) (r : R) : X.Opens :=
  f ⁻¹ᵁ (PrimeSpectrum.basicOpen r : (Sp R).Opens)

theorem DR_le_DR_of_dvd {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) {r s : R} (h : r ∣ s) :
    BasicOpenPreimage f s ≤ BasicOpenPreimage f r := by
  obtain ⟨c, rfl⟩ := h
  intro z hz hr
  exact hz (Ideal.mul_mem_right c _ hr)

theorem isAffineOpen_inf_basicOpen {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) {A : X.Opens} (hA : IsAffineOpen A)
    (s : R) : IsAffineOpen (A ⊓ BasicOpenPreimage f s) := by
  have e : BasicOpenPreimage f s = X.basicOpen (f.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv s)) := by
    rw [← Scheme.preimage_basicOpen, basicOpen_eq_of_affine]
  have := hA.basicOpen (X.presheaf.map (homOfLE (le_top.trans (Scheme.Hom.preimage_top f).ge :
    A ≤ f ⁻¹ᵁ ⊤)).op (f.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv s)))
  rwa [Scheme.basicOpen_res, ← e] at this

def Ext : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (X S : SmallScheme₄) (f : X ⟶ Sp R) [Flat f] [QuasiCompact f] [IsSeparated f] [LocallyOfFiniteType f]
    (fS : S ⟶ Sp K) [IsProper fS] (j : S ⟶ X) (ω : Coc X) (m L : ℕ) (t : Fin L → ∀ i, Γ(S, j ⁻¹ᵁ ω.U i)),
    IsPullback j fS f (spm (algebraMap R K)) → (∀ l, ω.Sec j m (t l)) →
    ∃ r₀ : R, r₀ ≠ 0 ∧ ∃ W : Fin L → X.Opens, (∀ l, j ⁻¹ᵁ W l = ω.nz j (t l) ∧ IsCompact (W l : Set X)) ∧
      ∀ r : R, r ≠ 0 → r₀ ∣ r → ∃ t' : Fin L → ∀ i, Γ(BasicOpenPreimage f r, (BasicOpenPreimage f r).ι ⁻¹ᵁ ω.U i),
        ∀ l, ω.Sec (BasicOpenPreimage f r).ι m (t' l) ∧ (BasicOpenPreimage f r).ι ''ᵁ ω.nz (BasicOpenPreimage f r).ι (t' l) = W l ⊓ BasicOpenPreimage f r

def AffSpread : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (X S : SmallScheme₄) (f : X ⟶ Sp R) [Flat f] [QuasiCompact f] [IsSeparated f] [LocallyOfFiniteType f]
    (fS : S ⟶ Sp K) [IsProper fS] (j : S ⟶ X), IsPullback j fS f (spm (algebraMap R K)) →
    ∀ W : X.Opens, IsCompact (W : Set X) → IsAffineOpen (j ⁻¹ᵁ W) → ∃ r : R, r ≠ 0 ∧ IsAffineOpen (W ⊓ BasicOpenPreimage f r)

def CovSpread : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (X S : SmallScheme₄) (f : X ⟶ Sp R) [Flat f] [QuasiCompact f] [IsSeparated f] [LocallyOfFiniteType f]
    (fS : S ⟶ Sp K) [IsProper fS] (j : S ⟶ X), IsPullback j fS f (spm (algebraMap R K)) →
    ∀ W : X.Opens, j ⁻¹ᵁ W = ⊤ → ∃ r : R, r ≠ 0 ∧ BasicOpenPreimage f r ≤ W

theorem spreadK_of (hE : Ext) (hA : AffSpread) (hC : CovSpread) : SpreadK := by
  intro R K _ _ _ _ _ X S f _ _ _ _ fS _ j ω hj hAm
  obtain ⟨m, L, t, hm, hsec, isAffineOpen_coverInter, hcov⟩ := hAm
  obtain ⟨r₀, hr₀, W, hW, hext⟩ := hE R K X S f fS j ω m L t hj hsec
  have hWa : ∀ l, ∃ r : R, r ≠ 0 ∧ IsAffineOpen (W l ⊓ BasicOpenPreimage f r) := fun l =>
    hA R K X S f fS j hj (W l) (hW l).2 (by rw [(hW l).1]; exact isAffineOpen_coverInter l)
  choose rl hrl hla using hWa
  obtain ⟨r', hr', hle⟩ := hC R K X S f fS j hj (⨆ l, W l)
    (by rw [Scheme.Hom.preimage_iSup]; simp only [fun l => (hW l).1]; exact hcov)
  have hprod : (∏ l, rl l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hrl l
  set r := r₀ * r' * ∏ l, rl l with hr
  have hr0 : r ≠ 0 := mul_ne_zero (mul_ne_zero hr₀ hr') hprod
  refine ⟨r, hr0, ?_⟩
  obtain ⟨t', ht'⟩ := hext r hr0 (Dvd.intro _ (mul_assoc _ _ _).symm)
  refine ⟨m, L, t', hm, fun l => (ht' l).1, fun l => ?_, ?_⟩
  · rw [← (BasicOpenPreimage f r).ι.isAffineOpen_iff_of_isOpenImmersion, (ht' l).2]
    have hle' : BasicOpenPreimage f r ≤ BasicOpenPreimage f (rl l) :=
      DR_le_DR_of_dvd f (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem rl (Finset.mem_univ l)) _)
    have e : W l ⊓ BasicOpenPreimage f r = (W l ⊓ BasicOpenPreimage f (rl l)) ⊓ BasicOpenPreimage f r := by
      rw [inf_assoc, inf_eq_right.mpr hle']
    rw [e]
    exact isAffineOpen_inf_basicOpen f (hla l) r
  · apply (BasicOpenPreimage f r).ι.image_injective
    simp only [Scheme.Hom.image_iSup, (fun l => (ht' l).2), Scheme.Opens.ι_image_top]
    rw [← iSup_inf_eq, inf_eq_right]
    exact (DR_le_DR_of_dvd f (⟨r₀ * ∏ l, rl l, by rw [hr]; ring⟩ : r' ∣ r)).trans hle

end UnitaryShimuraModels.AmpleSpreading

namespace UnitaryShimuraModels
theorem ampleSpread_of_affineSpread_of_coverSpread (hD : AmpleSpreading.Descend) (hE : AmpleSpreading.Ext) (hA : AmpleSpreading.AffSpread)
    (hC : AmpleSpreading.CovSpread) : AmpleSpread := ampleSpread_of_descend_of_spreadK hD (AmpleSpreading.spreadK_of hE hA hC)
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

theorem mem_of_generic {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X S : SmallScheme₄} (f : X ⟶ Sp R) (fS : S ⟶ Sp K) (j : S ⟶ X) (hj : IsPullback j fS f (spm (algebraMap R K)))
    (x : X) (hx : (f.base x).asIdeal = ⊥) : x ∈ Set.range j.base := by
  let y : Sp K := ⟨⊥, Ideal.isPrime_bot⟩
  have hy : f.base x = (spm (algebraMap R K)).base y := by
    apply PrimeSpectrum.ext
    rw [hx]
    change ⊥ = Ideal.comap (algebraMap R K) ⊥
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)]
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy
  refine ⟨hj.isoPullback.inv.base z, ?_⟩
  rw [← Scheme.Hom.comp_apply, hj.isoPullback_inv_fst, hz]

theorem covSpread_holds : CovSpread := by
  intro R K _ _ _ _ _ X S f _ _ _ _ fS _ j hj W hW
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have hgen : ∀ x : X, (f.base x).asIdeal = ⊥ → x ∈ W := by
    intro x hx
    obtain ⟨s, rfl⟩ := mem_of_generic f fS j hj x hx
    have : s ∈ j ⁻¹ᵁ W := by rw [hW]; trivial
    exact this
  obtain ⟨F, hirr, hC⟩ := NoetherianSpace.exists_finset_irreducible
    (⟨(W : Set X)ᶜ, W.isOpen.isClosed_compl⟩ : Closeds X)
  have hk : ∀ k : F, ∃ r : R, r ≠ 0 ∧ ∀ x ∈ ((k : Closeds X) : Set X), r ∈ (f.base x).asIdeal := by
    intro k
    obtain ⟨η, hη⟩ := QuasiSober.sober (hirr k) (k : Closeds X).isClosed
    have hηC : η ∈ (W : Set X)ᶜ := by
      have h1 : η ∈ ((k : Closeds X) : Set X) := hη.mem
      have h2 : ((k : Closeds X) : Set X) ⊆ (W : Set X)ᶜ := by
        have := congrArg (fun c : Closeds X => (c : Set X)) hC
        simp only [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion] at this
        intro y hy
        change y ∈ ((⟨(W : Set X)ᶜ, W.isOpen.isClosed_compl⟩ : Closeds X) : Set X)
        rw [this]
        exact Set.mem_biUnion k.2 hy
      exact h2 h1
    have hne : (f.base η).asIdeal ≠ ⊥ := fun h => hηC (hgen η h)
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨r, hr0, fun x hx => ?_⟩
    have hsp : f.base η ⤳ f.base x := (hη.specializes hx).map f.continuous
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr hsp hr
  choose rk hrk hmem using hk
  refine ⟨∏ k : F, rk k, Finset.prod_ne_zero_iff.mpr fun k _ => hrk k, ?_⟩
  intro x hx
  by_contra hxW
  have hxC : x ∈ ((F.sup id : Closeds X) : Set X) := by rw [← hC]; exact hxW
  simp only [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion, Set.mem_iUnion, Function.comp, id] at hxC
  obtain ⟨k, hkF, hxk⟩ := hxC
  exact hx (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem rk (Finset.mem_univ ⟨k, hkF⟩)) (hmem ⟨k, hkF⟩ x hxk))

end UnitaryShimuraModels.AmpleSpreading

namespace UnitaryShimuraModels
theorem ampleSpread_of_descend_of_ext_of_affineSpread (hD : AmpleSpreading.Descend) (hE : AmpleSpreading.Ext) (hA : AmpleSpreading.AffSpread) : AmpleSpread :=
  ampleSpread_of_affineSpread_of_coverSpread hD hE hA AmpleSpreading.covSpread_holds
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

def str {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) (U : X.Opens) : R →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom

theorem fromSpec_comp {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (str f U)) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Sp R)) hU le_top
  rw [← h, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  simp only [str, CommRingCat.ofHom_hom, Spec.map_comp]

theorem sec_pushout {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) {X Y : SmallScheme₄} (f : X ⟶ Sp R)
    (g : Y ⟶ Sp T) (a : Y ⟶ X) (h : IsPullback a g f (spm φ)) {U : X.Opens} (hU : IsAffineOpen U) :
    IsAffineOpen (a ⁻¹ᵁ U) ∧ IsPushout (CommRingCat.ofHom (str f U)) (CommRingCat.ofHom φ) (a.app U)
      (CommRingCat.ofHom (str g (a ⁻¹ᵁ U))) := by
  have h1 : IsPullback (a ∣_ U) ((a ⁻¹ᵁ U).ι ≫ g) (U.ι ≫ f) (spm φ) :=
    (isPullback_morphismRestrict a U).paste_vert h
  have h2 : IsPullback ((a ∣_ U) ≫ hU.isoSpec.hom) ((a ⁻¹ᵁ U).ι ≫ g)
      (Spec.map (CommRingCat.ofHom (str f U))) (spm φ) := by
    refine IsPullback.of_iso h1 (Iso.refl _) hU.isoSpec (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
    simp only [Iso.refl_hom, Category.comp_id, ← fromSpec_comp f hU, ← Category.assoc]
    rw [IsAffineOpen.isoSpec_hom_fromSpec]
  have hP := isPullback_SpecMap_pushout (CommRingCat.ofHom (str f U)) (CommRingCat.ofHom φ)
  have e := h2.isoIsPullback _ _ hP
  have hV : IsAffineOpen (a ⁻¹ᵁ U) := IsAffine.of_isIso e.hom
  refine ⟨hV, ?_⟩
  have hc : hV.isoSpec.hom ≫ Spec.map (a.app U) = (a ∣_ U) ≫ hU.isoSpec.hom := by
    rw [← cancel_mono hU.fromSpec]
    have := IsAffineOpen.SpecMap_appLE_fromSpec a hU hV le_rfl
    simp only [Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, morphismRestrict_ι]
    rw [Scheme.Hom.appLE_eq_app] at this
    rw [this, IsAffineOpen.isoSpec_hom_fromSpec_assoc]
  have h3 : IsPullback (Spec.map (a.app U)) (Spec.map (CommRingCat.ofHom (str g (a ⁻¹ᵁ U))))
      (Spec.map (CommRingCat.ofHom (str f U))) (spm φ) := by
    refine IsPullback.of_iso h2 hV.isoSpec (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simpa using hc.symm) ?_ (by simp) (by simp)
    simp only [Iso.refl_hom, Category.comp_id, ← fromSpec_comp g hV]
    rw [IsAffineOpen.isoSpec_hom_fromSpec_assoc]
  have hw : CommRingCat.ofHom (str f U) ≫ a.app U = CommRingCat.ofHom φ ≫ CommRingCat.ofHom (str g (a ⁻¹ᵁ U)) := by
    apply Spec.map_injective
    simpa only [Spec.map_comp] using h3.w
  have h4 : IsPullback (a.app U).op (CommRingCat.ofHom (str g (a ⁻¹ᵁ U))).op
      (CommRingCat.ofHom (str f U)).op (CommRingCat.ofHom φ).op :=
    IsPullback.of_map Scheme.Spec (congrArg Quiver.Hom.op hw) h3
  exact h4.unop.flip

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

theorem loc_of_pushout {R K A B : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [CommRing A] [CommRing B] (α : R →+* A) (β : A →+* B) (γ : K →+* B) (hfl : α.Flat)
    (H : IsPushout (CommRingCat.ofHom α) (CommRingCat.ofHom (algebraMap R K)) (CommRingCat.ofHom β)
      (CommRingCat.ofHom γ)) :
    Function.Injective β ∧ ∀ b : B, ∃ (d : R) (x : A), d ≠ 0 ∧ β x = β (α d) * b := by
  let := α.toAlgebra
  let := β.toAlgebra
  let := γ.toAlgebra
  let : Algebra R B := (β.comp α).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R K B := IsScalarTower.of_algebraMap_eq fun r => by
    have := congrArg (fun q => q.hom r) H.w
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
    exact this
  have hP : Algebra.IsPushout R K A B := CommRingCat.isPushout_iff_isPushout.mp H.flip
  have hL : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors R)) B :=
    (Algebra.isLocalization_iff_isPushout (A := K) (nonZeroDivisors R)).mpr hP.symm
  have : Module.Flat R A := hfl
  refine ⟨IsLocalization.injective (M := Algebra.algebraMapSubmonoid A (nonZeroDivisors R)) B ?_, fun b => ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A) hr
    refine mem_nonZeroDivisors_iff_right.mpr fun x hx => hreg ?_
    simp only [Algebra.smul_def, mul_zero]
    rw [mul_comm]; exact hx
  · obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid A (nonZeroDivisors R)) b
    obtain ⟨d, hd, hsd⟩ := s.2
    refine ⟨d, x, nonZeroDivisors.ne_zero hd, ?_⟩
    rw [mul_comm]
    have : (β (α d)) = algebraMap A B s := by rw [← hsd]; rfl
    rw [this]; exact hs.symm

theorem str_app {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) {X Y : SmallScheme₄} (f : X ⟶ Sp R)
    (g : Y ⟶ Sp T) (a : Y ⟶ X) (w : a ≫ f = g ≫ spm φ) (V : X.Opens) (r : R) :
    a.app V (str f V r) = str g (a ⁻¹ᵁ V) (φ r) := by
  have e1 : f.appLE ⊤ V le_top ≫ a.app V = (g ≫ spm φ).appLE ⊤ (a ⁻¹ᵁ V) le_top := by
    rw [← w, Scheme.Hom.app_eq_appLE]
    exact Scheme.Hom.appLE_comp_appLE a f ⊤ V (a ⁻¹ᵁ V) _ _
  have e2 := Scheme.Hom.comp_appLE g (spm φ) ⊤ (a ⁻¹ᵁ V) le_top
  have e3 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  have e4 : ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ V le_top) ≫ a.app V =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of T)).inv ≫ g.appLE ⊤ (a ⁻¹ᵁ V) le_top := by
    rw [Category.assoc, e1, e2, ← Category.assoc, ← Category.assoc, e3]
    rfl
  exact congr($(e4).hom r)

theorem str_map {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) {U V : X.Opens} (h : V ≤ U) (r : R) :
    X.presheaf.map (homOfLE h).op (str f U r) = str f V r := by
  have e := f.appLE_map (U := ⊤) (V := U) le_top (homOfLE h).op
  have e' : ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top) ≫ X.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ V le_top := by
    rw [Category.assoc, e]
  exact congr($(e').hom r)

theorem str_flat {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) [Flat f] {U : X.Opens} (hU : IsAffineOpen U) :
    (str f U).Flat := by
  have hfl : (f.appLE ⊤ U le_top).hom.Flat :=
    HasRingHomProperty.appLE (P := @Flat) f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have hi : ((Scheme.ΓSpecIso (.of R)).inv).hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  unfold str
  rw [CommRingCat.hom_comp]; exact RingHom.Flat.comp hi hfl

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {X S : SmallScheme₄} {f : X ⟶ Sp R} [Flat f] {fS : S ⟶ Sp K} {j : S ⟶ X}

theorem app_res {X Y : SmallScheme₄} (a : Y ⟶ X) {U V : X.Opens} (h : V ≤ U) (x : Γ(X, U)) :
    a.app V (X.presheaf.map (homOfLE h).op x) =
      Y.presheaf.map (homOfLE (a.preimage_mono h)).op (a.app U x) :=
  congr($(a.naturality (homOfLE h).op).hom x)

theorem aff_frac (hj : IsPullback j fS f (spm (algebraMap R K))) {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Injective (j.app U) ∧ ∀ b : Γ(S, j ⁻¹ᵁ U), ∃ (d : R) (x : Γ(X, U)), d ≠ 0 ∧
      j.app U x = j.app U (str f U d) * b :=
  loc_of_pushout (str f U) (j.app U).hom (str fS (j ⁻¹ᵁ U)) (str_flat f hU)
    (sec_pushout (algebraMap R K) f fS j hj hU).2

theorem inj_all (hj : IsPullback j fS f (spm (algebraMap R K))) (V : X.Opens) :
    Function.Injective (j.app V) := by
  intro x y hxy
  let ι := {A : X.Opens // IsAffineOpen A ∧ A ≤ V}
  refine X.sheaf.eq_of_locally_eq' (fun A : ι => A.1) V (fun A => homOfLE A.2.2) ?_ x y fun A => ?_
  · intro p hp
    obtain ⟨A, hA, hpA, hAV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hp
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨A, hA, hAV⟩, hpA⟩
  · apply (aff_frac hj A.2.1).1
    have := app_res j A.2.2 x
    have h2 := app_res j A.2.2 y
    change j.app _ (X.presheaf.map _ x) = j.app _ (X.presheaf.map _ y)
    rw [this, h2, hxy]

theorem frac_all (hj : IsPullback j fS f (spm (algebraMap R K))) {W : X.Opens} (hW : IsCompact (W : Set X))
    (b : Γ(S, j ⁻¹ᵁ W)) : ∃ (d : R) (x : Γ(X, W)), d ≠ 0 ∧ j.app W x = j.app W (str f W d) * b := by
  classical
  obtain ⟨Us, hUs, hfin, hWs⟩ := X.isBasis_affineOpens.exists_finite_of_isCompact hW
  have : Fintype Us := hfin.fintype
  have hle : ∀ i : Us, i.1 ≤ W := fun i => hWs ▸ le_sSup i.2
  have hA : ∀ i : Us, IsAffineOpen i.1 := fun i => hUs i.2
  let rb : ∀ T : X.Opens, T ≤ W → Γ(S, j ⁻¹ᵁ T) := fun T h =>
    S.presheaf.map (homOfLE (j.preimage_mono h)).op b
  have hrb : ∀ (T T' : X.Opens) (h : T ≤ W) (h' : T' ≤ T),
      S.presheaf.map (homOfLE (j.preimage_mono h')).op (rb T h) = rb T' (h'.trans h) := by
    intro T T' h h'
    simp only [rb]
    rw [← CommRingCat.comp_apply, ← S.presheaf.map_comp]
    rfl
  choose d x hd hx using fun i : Us => (aff_frac hj (hA i)).2 (rb i.1 (hle i))
  let D : R := ∏ i, d i
  let e : Us → R := fun i => ∏ k ∈ Finset.univ.erase i, d k
  have hde : ∀ i, d i * e i = D := fun i => Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  let sf : ∀ i : Us, Γ(X, i.1) := fun i => x i * str f i.1 (e i)
  have hsf : ∀ i : Us, j.app i.1 (sf i) = j.app i.1 (str f i.1 D) * rb i.1 (hle i) := by
    intro i
    simp only [sf]
    rw [map_mul, hx, ← hde, map_mul, map_mul]
    ring
  have hloc : ∀ (i : Us) (T : X.Opens) (h : T ≤ i.1), j.app T (X.presheaf.map (homOfLE h).op (sf i)) =
      j.app T (str f T D) * rb T (h.trans (hle i)) := by
    intro i T h
    rw [app_res j h, hsf, map_mul, ← app_res j h, str_map f h, hrb i.1 T (hle i) h]
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 (fun i : Us => i.1) sf := by
    intro i k
    apply inj_all hj
    have h1 := hloc i (i.1 ⊓ k.1) inf_le_left
    have h2 := hloc k (i.1 ⊓ k.1) inf_le_right
    exact h1.trans h2.symm
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' (fun i : Us => i.1) W (fun i => homOfLE (hle i))
    (by rw [hWs, sSup_eq_iSup']) sf hcomp
  refine ⟨D, s, hD, ?_⟩
  refine S.sheaf.eq_of_locally_eq' (fun i : Us => j ⁻¹ᵁ i.1) (j ⁻¹ᵁ W)
    (fun i => homOfLE (j.preimage_mono (hle i))) ?_ _ _ fun i => ?_
  · have : j ⁻¹ᵁ W = ⨆ i : Us, j ⁻¹ᵁ i.1 := by
      rw [← Scheme.Hom.preimage_iSup, ← sSup_eq_iSup', ← hWs]
    exact this.le
  · have h1 := app_res j (hle i) s
    have h2 := app_res j (hle i) (str f W D)
    change S.presheaf.map _ _ = S.presheaf.map _ _
    rw [map_mul]
    erw [← h1, ← h2]
    have h3 := hs i
    change X.presheaf.map _ s = sf i at h3
    erw [h3, hsf, str_map]

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

def Rel {X : SmallScheme₄} (ω : Coc X) (m : ℕ) (a : ∀ i, Γ(X, ω.U i)) : Prop := ∀ i k,
  X.presheaf.map (homOfLE (inf_le_left : ω.U i ⊓ ω.U k ≤ _)).op (a i) =
    (ω.c i k : Γ(X, ω.U i ⊓ ω.U k)) ^ m * X.presheaf.map (homOfLE (inf_le_right : ω.U i ⊓ ω.U k ≤ _)).op (a k)

theorem sec_pull {X Y : SmallScheme₄} (ω : Coc X) {m : ℕ} {a : ∀ i, Γ(X, ω.U i)} (h : Rel ω m a) (b : Y ⟶ X) :
    ω.Sec b m (fun i => b.app _ (a i)) := by
  intro i k
  rw [← app_res b inf_le_left, h i k, map_mul, map_pow, app_res b inf_le_right]

theorem nz_pull {X Y : SmallScheme₄} (ω : Coc X) (a : ∀ i, Γ(X, ω.U i)) (b : Y ⟶ X) :
    ω.nz b (fun i => b.app _ (a i)) = b ⁻¹ᵁ ⨆ i, X.basicOpen (a i) := by
  simp only [Coc.nz, Scheme.Hom.preimage_iSup, Scheme.preimage_basicOpen]

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {X S : SmallScheme₄} {f : X ⟶ Sp R} [Flat f] {fS : S ⟶ Sp K} {j : S ⟶ X}

theorem unit_str (hj : IsPullback j fS f (spm (algebraMap R K))) (V : X.Opens) {d : R} (hd : d ≠ 0) :
    IsUnit (j.app V (str f V d)) := by
  rw [str_app (algebraMap R K) f fS j hj.w]
  refine IsUnit.map _ (IsUnit.mk0 _ ?_)
  exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hd

theorem sec_frac (hj : IsPullback j fS f (spm (algebraMap R K))) (ω : Coc X) (m : ℕ)
    (t : ∀ i, Γ(S, j ⁻¹ᵁ ω.U i)) (hs : ω.Sec j m t) :
    ∃ (d : R) (a : ∀ i, Γ(X, ω.U i)), d ≠ 0 ∧ (∀ i, j.app _ (a i) = j.app _ (str f _ d) * t i) ∧ Rel ω m a := by
  classical
  choose d x hd hx using fun i => (aff_frac hj (ω.aff i)).2 (t i)
  let D : R := ∏ i, d i
  let e : ω.I → R := fun i => ∏ k ∈ Finset.univ.erase i, d k
  have hde : ∀ i, d i * e i = D := fun i => Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hsf : ∀ i, j.app (ω.U i) (x i * str f _ (e i)) = j.app (ω.U i) (str f _ D) * t i := by
    intro i
    rw [map_mul, hx, ← hde, map_mul, map_mul]
    ring
  refine ⟨D, fun i => x i * str f _ (e i), hD, hsf, fun i k => ?_⟩
  apply inj_all hj
  have e1 := app_res j (inf_le_left : ω.U i ⊓ ω.U k ≤ _) (x i * str f _ (e i))
  have e2 := app_res j (inf_le_right : ω.U i ⊓ ω.U k ≤ _) (x k * str f _ (e k))
  rw [hsf i] at e1
  rw [hsf k] at e2
  change j.app _ (X.presheaf.map _ (x i * str f _ (e i))) = j.app _ (_ ^ m * X.presheaf.map _ (x k * str f _ (e k)))
  rw [e1, map_mul, map_mul, map_pow, e2, map_mul, hs i k, ← app_res j inf_le_left, ← app_res j inf_le_right,
    str_map f inf_le_left, str_map f inf_le_right]
  ring

theorem ext_holds₂ : Ext := by
  intro R K _ _ _ _ _ X S f _ _ _ _ fS _ j ω m L t hj hsec
  choose d a hd ha hrel using fun l => sec_frac hj ω m (t l) (hsec l)
  refine ⟨1, one_ne_zero, fun l => ⨆ i, X.basicOpen (a l i), fun l => ⟨?_, ?_⟩, fun r hr _ =>
    ⟨fun l i => (BasicOpenPreimage f r).ι.app _ (a l i), fun l => ⟨sec_pull ω (hrel l) _, ?_⟩⟩⟩
  · rw [← nz_pull]
    simp only [Coc.nz, ha]
    refine iSup_congr fun i => ?_
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (unit_str hj _ (hd l))]
    simpa using S.basicOpen_le _
  · rw [TopologicalSpace.Opens.coe_iSup]
    exact isCompact_iUnion fun i => ((ω.aff i).basicOpen _).isCompact
  · rw [nz_pull, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

theorem exists_basicOpen_preimage_le_of_generic {R : Type} [CommRing R] [IsDomain R] {T : SmallScheme₄} [NoetherianSpace T] (φ : T ⟶ Sp R) (W : T.Opens)
    (hgen : ∀ x : T, (φ.base x).asIdeal = ⊥ → x ∈ W) : ∃ r : R, r ≠ 0 ∧ BasicOpenPreimage φ r ≤ W := by
  obtain ⟨F, hirr, hC⟩ := NoetherianSpace.exists_finset_irreducible
    (⟨(W : Set T)ᶜ, W.isOpen.isClosed_compl⟩ : Closeds T)
  have hk : ∀ k : F, ∃ r : R, r ≠ 0 ∧ ∀ x ∈ ((k : Closeds T) : Set T), r ∈ (φ.base x).asIdeal := by
    intro k
    obtain ⟨η, hη⟩ := QuasiSober.sober (hirr k) (k : Closeds T).isClosed
    have hηC : η ∈ (W : Set T)ᶜ := by
      have h1 : η ∈ ((k : Closeds T) : Set T) := hη.mem
      have h2 : ((k : Closeds T) : Set T) ⊆ (W : Set T)ᶜ := by
        have := congrArg (fun c : Closeds T => (c : Set T)) hC
        simp only [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion] at this
        intro y hy
        change y ∈ ((⟨(W : Set T)ᶜ, W.isOpen.isClosed_compl⟩ : Closeds T) : Set T)
        rw [this]
        exact Set.mem_biUnion k.2 hy
      exact h2 h1
    have hne : (φ.base η).asIdeal ≠ ⊥ := fun h => hηC (hgen η h)
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨r, hr0, fun x hx => ?_⟩
    have hsp : φ.base η ⤳ φ.base x := (hη.specializes hx).map φ.continuous
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr hsp hr
  choose rk hrk hmem using hk
  refine ⟨∏ k : F, rk k, Finset.prod_ne_zero_iff.mpr fun k _ => hrk k, ?_⟩
  intro x hx
  by_contra hxW
  have hxC : x ∈ ((F.sup id : Closeds T) : Set T) := by rw [← hC]; exact hxW
  simp only [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion, Set.mem_iUnion, Function.comp, id] at hxC
  obtain ⟨k, hkF, hxk⟩ := hxC
  exact hx (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem rk (Finset.mem_univ ⟨k, hkF⟩)) (hmem ⟨k, hkF⟩ x hxk))

theorem basicOpen_str {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) (V : X.Opens) (r : R) :
    X.basicOpen (str f V r) = V ⊓ BasicOpenPreimage f r := by
  have e : BasicOpenPreimage f r = X.basicOpen (f.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) := by
    rw [← Scheme.preimage_basicOpen, basicOpen_eq_of_affine]
  have h : str f V r = X.presheaf.map (homOfLE (le_top.trans (Scheme.Hom.preimage_top f).ge : V ≤ f ⁻¹ᵁ ⊤)).op
      (f.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) := rfl
  rw [h, Scheme.basicOpen_res, ← e]

theorem isUnit_of_le_basicOpen_of_dvd {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) {Q : X.Opens} {r d : R} (h : Q ≤ BasicOpenPreimage f r)
    (hd : d ∣ r) : IsUnit (str f Q d) := by
  refine isUnit_of_dvd_unit (map_dvd (str f Q) hd) ?_
  have hb : Q ≤ X.basicOpen (str f ⊤ r) := by rw [basicOpen_str]; exact le_inf le_top h
  have u := RingedSpace.isUnit_res_basicOpen X.toRingedSpace (str f ⊤ r)
  have u' : IsUnit (str f (X.basicOpen (str f ⊤ r)) r) := by
    rw [← str_map f (X.basicOpen_le (str f ⊤ r))]; exact u
  rw [← str_map f hb]
  exact u'.map _

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {X S : SmallScheme₄} {f : X ⟶ Sp R} [Flat f] {fS : S ⟶ Sp K} {j : S ⟶ X}

theorem spread_sec {W Q : X.Opens} (hQ : Q ≤ W) (x : Γ(X, W)) (d : R) (b : Γ(S, j ⁻¹ᵁ W))
    (hx : j.app W x = j.app W (str f W d) * b) (hu : IsUnit (str f Q d)) :
    ∃ y : Γ(X, Q), j.app Q y = S.presheaf.map (homOfLE (j.preimage_mono hQ)).op b ∧
      X.basicOpen y = Q ⊓ X.basicOpen x := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨(↑u⁻¹ : Γ(X, Q)) * X.presheaf.map (homOfLE hQ).op x, ?_, ?_⟩
  · rw [map_mul, app_res j hQ, hx, map_mul, ← app_res j hQ, str_map f hQ, ← hu, ← mul_assoc, ← map_mul,
      Units.inv_mul, map_one, one_mul]
  · rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ u⁻¹.isUnit, Scheme.basicOpen_res]
    simp

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

theorem spread_le {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X S : SmallScheme₄} [NoetherianSpace X] (f : X ⟶ Sp R) (fS : S ⟶ Sp K) (j : S ⟶ X)
    (hj : IsPullback j fS f (spm (algebraMap R K))) (V A : X.Opens) (h : j ⁻¹ᵁ V ≤ j ⁻¹ᵁ A) :
    ∃ r : R, r ≠ 0 ∧ V ⊓ BasicOpenPreimage f r ≤ A := by
  have : NoetherianSpace V := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  obtain ⟨r, hr, hle⟩ := exists_basicOpen_preimage_le_of_generic (T := V) (V.ι ≫ f) (V.ι ⁻¹ᵁ A) (fun x hx => by
    obtain ⟨s, hs⟩ := mem_of_generic f fS j hj x.1 hx
    have h1 : s ∈ j ⁻¹ᵁ V := by change j.base s ∈ V; rw [hs]; exact x.2
    have h2 : s ∈ j ⁻¹ᵁ A := h h1
    change x.1 ∈ A
    rw [← hs]; exact h2)
  refine ⟨r, hr, fun x hx => ?_⟩
  have := @hle ⟨x, hx.1⟩ hx.2
  exact this

theorem affSpread_holds : AffSpread := by
  intro R K _ _ _ _ _ X S f _ _ _ _ fS _ j hj W hWc hWa
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  classical
  obtain ⟨Us, hUs, hfin, hWs⟩ := X.isBasis_affineOpens.exists_finite_of_isCompact hWc
  let G : Set Γ(S, j ⁻¹ᵁ W) := {g | ∃ A ∈ Us, S.basicOpen g ≤ j ⁻¹ᵁ A}
  have hG : Ideal.span G = ⊤ := by
    rw [← hWa.self_le_iSup_basicOpen_iff]
    intro p hp
    have h1 : j.base p ∈ sSup Us := hWs ▸ hp
    obtain ⟨A, hA, hpA⟩ := Opens.mem_sSup.mp h1
    obtain ⟨g, hg, hpg⟩ := hWa.exists_basicOpen_le (V := j ⁻¹ᵁ A) ⟨p, hpA⟩ hp
    exact Opens.mem_iSup.mpr ⟨⟨g, A, hA, hg⟩, hpg⟩
  obtain ⟨G', hG'sub, hG'⟩ := (Ideal.span_eq_top_iff_finite G).mp hG
  have h1 : (1 : Γ(S, j ⁻¹ᵁ W)) ∈ Ideal.span (G' : Set Γ(S, j ⁻¹ᵁ W)) := by rw [hG']; trivial
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp h1
  choose A hAUs hgA using fun g : G' => hG'sub g.2
  choose d x hd hx using fun g : G' => frac_all hj hWc g.1
  choose e y he hy using fun g : G' => frac_all hj hWc (c g.1)
  have hgen : ∀ g : G', j ⁻¹ᵁ (X.basicOpen (x g)) ≤ j ⁻¹ᵁ (A g) := by
    intro g
    rw [Scheme.preimage_basicOpen, hx, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (unit_str hj _ (hd g))]
    exact inf_le_right.trans (hgA g)
  choose r hr hle using fun g => spread_le f fS j hj _ (A g) (hgen g)
  let ρ : R := (∏ g, d g) * (∏ g, e g) * ∏ g, r g
  have hρ : ρ ≠ 0 := mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun g _ => hd g)
    (Finset.prod_ne_zero_iff.mpr fun g _ => he g)) (Finset.prod_ne_zero_iff.mpr fun g _ => hr g)
  have hdρ : ∀ g, d g ∣ ρ := fun g =>
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem d (Finset.mem_univ g)) _) _
  have heρ : ∀ g, e g ∣ ρ := fun g =>
    Dvd.dvd.mul_right (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem e (Finset.mem_univ g)) _) _
  have hrρ : ∀ g, r g ∣ ρ := fun g => Dvd.dvd.mul_left (Finset.dvd_prod_of_mem r (Finset.mem_univ g)) _
  refine ⟨ρ, hρ, ?_⟩
  have hQW : W ⊓ BasicOpenPreimage f ρ ≤ W := inf_le_left
  have hQD : W ⊓ BasicOpenPreimage f ρ ≤ BasicOpenPreimage f ρ := inf_le_right
  choose g' hg'1 hg'2 using fun g : G' => spread_sec hQW (x g) (d g) g.1 (hx g) (isUnit_of_le_basicOpen_of_dvd f hQD (hdρ g))
  choose h' hh'1 _ using fun g : G' => spread_sec hQW (y g) (e g) (c g.1) (hy g) (isUnit_of_le_basicOpen_of_dvd f hQD (heρ g))
  have hsum : ∑ g : G', h' g * g' g = 1 := by
    apply inj_all hj (W ⊓ BasicOpenPreimage f ρ)
    rw [map_sum, map_one]
    simp only [map_mul, hh'1, hg'1]
    have := congrArg (S.presheaf.map (homOfLE (j.preimage_mono hQW)).op).hom hc
    rw [map_one, ← Finset.sum_coe_sort, map_sum] at this
    simpa only [smul_eq_mul, map_mul] using this
  apply isAffineOpen_of_isAffineOpen_basicOpen (W ⊓ BasicOpenPreimage f ρ) (Set.range g')
  · rw [Ideal.eq_top_iff_one, ← hsum]
    exact Ideal.sum_mem _ fun g _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, rfl⟩)
  · rintro _ ⟨g, rfl⟩
    have hAW : A g ≤ W := hWs ▸ le_sSup (hAUs g)
    have hAff := isAffineOpen_inf_basicOpen f (hUs (hAUs g)) ρ
    have hAQ : A g ⊓ BasicOpenPreimage f ρ ≤ W ⊓ BasicOpenPreimage f ρ := inf_le_inf_right _ hAW
    have hle' : X.basicOpen (g' g) ≤ A g ⊓ BasicOpenPreimage f ρ := by
      rw [hg'2]
      refine le_inf ?_ (inf_le_left.trans inf_le_right)
      have hD : W ⊓ BasicOpenPreimage f ρ ≤ BasicOpenPreimage f (r g) := inf_le_right.trans (DR_le_DR_of_dvd f (hrρ g))
      exact (le_inf inf_le_right (inf_le_left.trans hD)).trans (hle g)
    have := hAff.basicOpen (X.presheaf.map (homOfLE hAQ).op (g' g))
    rwa [Scheme.basicOpen_res, inf_eq_right.mpr hle'] at this

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

theorem basis_of_pushout {K Ω A B ι : Type} [Field K] [Field Ω] [Algebra K Ω] [CommRing A] [CommRing B]
    (α : K →+* A) (β : A →+* B) (γ : Ω →+* B)
    (H : IsPushout (CommRingCat.ofHom α) (CommRingCat.ofHom (algebraMap K Ω)) (CommRingCat.ofHom β)
      (CommRingCat.ofHom γ)) (e : Module.Basis ι K Ω) :
    (∀ y : B, ∃ c : ι →₀ A, y = c.sum fun b x => β x * γ (e b)) ∧
      ∀ c c' : ι →₀ A, (c.sum fun b x => β x * γ (e b)) = (c'.sum fun b x => β x * γ (e b)) → c = c' := by
  let _ := α.toAlgebra
  let _ := β.toAlgebra
  let _ := γ.toAlgebra
  let _ : Algebra K B := (β.comp α).toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K Ω B := IsScalarTower.of_algebraMap_eq fun r => by
    have := congrArg (fun q => q.hom r) H.w
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
    exact this
  have hP : Algebra.IsPushout K A Ω B := CommRingCat.isPushout_iff_isPushout.mp H
  let E : Module.Basis ι A B := (Algebra.TensorProduct.basis A e).map (Algebra.IsPushout.equiv K A Ω B).toLinearEquiv
  have hE : ∀ b, E b = γ (e b) := fun b => by
    simp only [E, Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
    refine (Algebra.IsPushout.equiv_tmul (R := K) (S := A) (R' := Ω) (S' := B) (1 : A) (e b)).trans ?_
    rw [map_one, one_mul]
    rfl
  have hs : ∀ c : ι →₀ A, (c.sum fun b x => β x * γ (e b)) = E.repr.symm c := fun c => by
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun b _ => ?_
    rw [hE, Algebra.smul_def]
    rfl
  refine ⟨fun y => ⟨E.repr y, ?_⟩, fun c c' h => ?_⟩
  · rw [hs, LinearEquiv.symm_apply_apply]
  · rw [hs, hs] at h
    exact E.repr.symm.injective h

theorem basicOpen_sum_le {T : SmallScheme₄} {V : T.Opens} {ι : Type} (F : Finset ι) (y : ι → Γ(T, V)) :
    T.basicOpen (∑ b ∈ F, y b) ≤ ⨆ b ∈ F, T.basicOpen (y b) := by
  intro p hp
  have hpV : p ∈ V := T.basicOpen_le _ hp
  by_contra hn
  have hall : ∀ b ∈ F, T.presheaf.germ V p hpV (y b) ∈ IsLocalRing.maximalIdeal (T.presheaf.stalk p) := by
    intro b hb
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen _ _ _ hpV]
    intro h
    exact hn (Opens.mem_iSup.mpr ⟨b, Opens.mem_iSup.mpr ⟨hb, h⟩⟩)
  rw [Scheme.mem_basicOpen _ _ _ hpV, map_sum] at hp
  exact (IsLocalRing.mem_maximalIdeal _).mp (Ideal.sum_mem _ hall) hp

instance spm_surj {K Ω : Type} [Field K] [Field Ω] (σ : K →+* Ω) : Surjective (spm σ) := ⟨fun x => by
  obtain ⟨y⟩ : Nonempty (Sp Ω) := inferInstance
  exact ⟨y, Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩

theorem affine_descent {K Ω : Type} [Field K] [Field Ω] (σ : K →+* Ω) {S Y : SmallScheme₄} (fS : S ⟶ Sp K)
    (g : Y ⟶ Sp Ω) (π : Y ⟶ S) (h : IsPullback π g fS (spm σ)) (N : S.Opens) (hN : IsAffineOpen (π ⁻¹ᵁ N)) :
    IsAffineOpen N := by
  have h1 : IsPullback (π ∣_ N) ((π ⁻¹ᵁ N).ι ≫ g) (N.ι ≫ fS) (spm σ) :=
    (isPullback_morphismRestrict π N).paste_vert h
  have : IsAffine (π ⁻¹ᵁ N) := hN
  have hq : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) (spm σ) := by
    refine ⟨⟨inferInstance, Flat.SpecMap_iff.mpr ?_⟩, inferInstance⟩
    let _ := σ.toAlgebra
    have : Module.Flat K Ω := inferInstance
    exact this
  have := IsAffineHom.descendsAlong_surjective_inf_flat_inf_quasiCompact
  have h2 : IsAffineHom (N.ι ≫ fS) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) h1.flip hq inferInstance
  exact isAffine_of_isAffineHom (N.ι ≫ fS)

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

variable {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] {S Y : SmallScheme₄} {fS : S ⟶ Sp K} {g : Y ⟶ Sp Ω}
  {π : Y ⟶ S}

theorem coef (h : IsPullback π g fS (spm (algebraMap K Ω))) (e : Module.Basis ι K Ω) {U : S.Opens}
    (hU : IsAffineOpen U) :
    (∀ y : Γ(Y, π ⁻¹ᵁ U), ∃ c : ι →₀ Γ(S, U), y = c.sum fun b x => π.app U x * str g _ (e b)) ∧
      ∀ c c' : ι →₀ Γ(S, U), (c.sum fun b x => π.app U x * str g _ (e b)) =
        (c'.sum fun b x => π.app U x * str g _ (e b)) → c = c' :=
  basis_of_pushout (str fS U) (π.app U).hom (str g (π ⁻¹ᵁ U)) (sec_pushout (algebraMap K Ω) fS g π h hU).2 e

theorem push (e : ι → Ω) {U V : S.Opens} (hV : V ≤ U) (c : ι →₀ Γ(S, U)) :
    Y.presheaf.map (homOfLE (π.preimage_mono hV)).op (c.sum fun b x => π.app U x * str g _ (e b)) =
      (c.mapRange (S.presheaf.map (homOfLE hV).op) (map_zero _)).sum
        (fun b x => π.app V x * str g _ (e b)) := by
  rw [Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [map_mul, ← app_res π hV, str_map g]

theorem sec_coef {X : SmallScheme₄} (j : S ⟶ X) (h : IsPullback π g fS (spm (algebraMap K Ω)))
    (e : Module.Basis ι K Ω) (ω : Coc X) (haf : ∀ i, IsAffineOpen (j ⁻¹ᵁ ω.U i))
    (hinf : ∀ i k, IsAffineOpen (j ⁻¹ᵁ (ω.U i ⊓ ω.U k))) {m : ℕ} (s : ∀ i, Γ(Y, (π ≫ j) ⁻¹ᵁ ω.U i))
    (hs : ω.Sec (π ≫ j) m s) :
    ∃ (c : ι → ∀ i, Γ(S, j ⁻¹ᵁ ω.U i)) (F : Finset ι), (∀ b, ω.Sec j m (c b)) ∧
      ω.nz (π ≫ j) s ≤ ⨆ b ∈ F, π ⁻¹ᵁ ω.nz j (c b) := by
  classical
  choose c hc using fun i => (coef h e (haf i)).1 (s i)
  refine ⟨fun b i => c i b, Finset.univ.biUnion fun i => (c i).support, fun b i k => ?_, ?_⟩
  · have hl : j ⁻¹ᵁ (ω.U i ⊓ ω.U k) ≤ j ⁻¹ᵁ ω.U i := j.preimage_mono inf_le_left
    have hr : j ⁻¹ᵁ (ω.U i ⊓ ω.U k) ≤ j ⁻¹ᵁ ω.U k := j.preimage_mono inf_le_right
    let J : Γ(S, j ⁻¹ᵁ (ω.U i ⊓ ω.U k)) := j.app _ (ω.c i k : Γ(X, ω.U i ⊓ ω.U k)) ^ m
    let c1 := (c i).mapRange (S.presheaf.map (homOfLE hl).op) (map_zero _)
    let c2 := ((c k).mapRange (S.presheaf.map (homOfLE hr).op) (map_zero _)).mapRange (fun x => J * x) (mul_zero _)
    have key : c1 = c2 := by
      apply (coef h e (hinf i k)).2
      rw [← push e hl, ← hc i, Finsupp.sum_mapRange_index (by simp)]
      have e1 : Y.presheaf.map (homOfLE (π.preimage_mono hl)).op (s i) = π.app _ J *
          Y.presheaf.map (homOfLE (π.preimage_mono hr)).op (s k) := by
        have := hs i k
        rw [map_pow]
        exact this
      rw [e1, hc k, push e hr, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun b _ => ?_
      rw [map_mul, mul_assoc]
    have := congrArg (fun q => q b) key
    simpa only [c1, c2, Finsupp.mapRange_apply] using this
  · refine iSup_le fun i => ?_
    rw [hc i, Finsupp.sum]
    refine (basicOpen_sum_le _ _).trans (iSup₂_le fun b hb => ?_)
    have hb1 : Y.basicOpen (π.app (j ⁻¹ᵁ ω.U i) (c i b) * str g (π ⁻¹ᵁ j ⁻¹ᵁ ω.U i) (e b)) ≤
        π ⁻¹ᵁ S.basicOpen (c i b) := by
      rw [Scheme.basicOpen_mul, Scheme.preimage_basicOpen]
      exact inf_le_left
    have hb2 : π ⁻¹ᵁ S.basicOpen (c i b) ≤ π ⁻¹ᵁ ω.nz j (fun i => c i b) :=
      π.preimage_mono (le_iSup (fun i' => S.basicOpen (c i' b)) i)
    exact (hb1.trans hb2).trans (le_iSup₂_of_le b (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hb⟩) le_rfl)

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

theorem descend_holds₂ : Descend := by
  intro R K Ω _ _ _ _ _ _ σ X S Y f _ _ _ _ fS _ j g a ω hj ha hA
  have hc : spm (σ.comp (algebraMap R K)) = spm σ ≫ spm (algebraMap R K) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨π, rfl, hπf⟩ : ∃ π : Y ⟶ S, π ≫ j = a ∧ π ≫ fS = g ≫ spm σ := by
    have hw : a ≫ f = (g ≫ spm σ) ≫ spm (algebraMap R K) := by rw [ha.w, Category.assoc, hc]
    exact ⟨hj.lift a (g ≫ spm σ) hw, hj.lift_fst _ _ _, hj.lift_snd _ _ _⟩
  have hπ : IsPullback π g fS (spm σ) := IsPullback.of_right (hc ▸ ha) hπf hj
  have : IsProper g := MorphismProperty.of_isPullback hπ inferInstance
  have hsurj : Surjective π := MorphismProperty.of_isPullback hπ.flip inferInstance
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have haf : ∀ i, IsAffineOpen (j ⁻¹ᵁ ω.U i) := fun i =>
    (sec_pushout (algebraMap R K) f fS j hj (ω.aff i)).1
  have hinf : ∀ i k, IsAffineOpen (j ⁻¹ᵁ (ω.U i ⊓ ω.U k)) := fun i k =>
    (sec_pushout (algebraMap R K) f fS j hj ((ω.aff i).inf (ω.aff k))).1
  have hA' := hA
  obtain ⟨m, r, s, hm, hsec, -, hcov⟩ := hA
  let _ := σ.toAlgebra
  choose c F hcs hle using fun l => sec_coef j hπ (Module.Basis.ofVectorSpace K Ω) ω haf hinf (s l) (hsec l)
  let eqv := Fintype.equivFin (Σ l, F l)
  refine ⟨m, _, fun q => c (eqv.symm q).1 (eqv.symm q).2.1, hm, fun q => hcs _ _, fun q => ?_, ?_⟩
  · refine affine_descent σ fS g π hπ _ ?_
    rw [← nz_comp]
    exact part2 projMap_holds Ω X Y g (π ≫ j) ω m _ hA' hm (sec_comp ω j π (hcs _ _))
  · rw [eq_top_iff]
    intro p _
    obtain ⟨y, rfl⟩ := hsurj.surj p
    have hy : y ∈ ⨆ l, ω.nz (π ≫ j) (s l) := by rw [hcov]; trivial
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp hy
    have h2 := hle l hl
    obtain ⟨b, h3⟩ := Opens.mem_iSup.mp h2
    obtain ⟨hb, h4⟩ := Opens.mem_iSup.mp h3
    refine Opens.mem_iSup.mpr ⟨eqv ⟨l, b, hb⟩, ?_⟩
    have h5 : ∀ z : (Σ l, F l), z = ⟨l, b, hb⟩ → π y ∈ ω.nz j (c z.1 z.2.1) := by
      rintro _ rfl
      exact h4
    exact h5 _ (eqv.symm_apply_apply _)

end UnitaryShimuraModels.AmpleSpreading

namespace UnitaryShimuraModels
theorem ampleSpread_holds : AmpleSpread :=
  ampleSpread_of_descend_of_ext_of_affineSpread AmpleSpreading.descend_holds₂ AmpleSpreading.ext_holds₂ AmpleSpreading.affSpread_holds
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}

theorem comp_add_left (a b : Hom Y Z) (c : Hom X Y) : Hom.comp (a + b) c = Hom.comp a c + Hom.comp b c :=
  Subtype.ext (Hom.add_app a b X.f c.1)
theorem comp_add_right (a : Hom Y Z) (b c : Hom X Y) : Hom.comp a (b + c) = Hom.comp a b + Hom.comp a c :=
  Subtype.ext (map_add (Hom.app a X.f) b.1 c.1)

theorem quot_holds : Quot := by
  intro Ω _ _ _ g X O _ i H ⟨N, hN, hH⟩ hst
  obtain ⟨X', φ, hi, hs, hk, hkill⟩ := quot_core H N hN hH
  obtain ⟨ψ, e1, -⟩ := factor_holds Ω g g g X X' X φ (N • Hom.id X) hi (hkill X _ fun x hx => by
    rw [Cl.app_nsmul_id]; exact hH x hx)
  have e2 := (isogOf_holds Ω g X X' φ ψ N hN e1).2
  have hb : ∀ b : O, ∃ c : End X', Hom.comp (End.h c) φ = Hom.comp φ (End.h (i b)) := fun b => by
    obtain ⟨c, hc, -⟩ := factor_holds Ω g g g X X' X' φ (Hom.comp φ (End.h (i b))) hi (hkill X' _ fun x hx => by
      rw [Hom.comp_app]; exact (hk _).2 (hst b x hx))
    exact ⟨c, hc⟩
  choose f hf using hb
  have c : ∀ {a b : End X'}, Hom.comp (End.h a) φ = Hom.comp (End.h b) φ → a = b :=
    fun h => cancel_right φ ψ N hN e1 h
  have m1 : f 1 = 1 := c ((hf 1).trans (by rw [map_one]; exact (comp_id φ).trans (id_comp φ).symm))
  have mm : ∀ a b, f (a * b) = f a * f b := fun a b => by
    have e : Hom.comp (End.h (f a * f b)) φ = Hom.comp φ (Hom.comp (End.h (i a)) (End.h (i b))) := by
      show Hom.comp (Hom.comp (End.h (f a)) (End.h (f b))) φ = _
      rw [comp_assoc, hf, ← comp_assoc, hf, comp_assoc]
    exact c (((hf _).trans (by rw [map_mul]; rfl)).trans e.symm)
  have ma : ∀ a b, f (a + b) = f a + f b := fun a b => by
    have e : Hom.comp (End.h (f a + f b)) φ = Hom.comp φ (End.h (i a) + End.h (i b)) := by
      show Hom.comp (End.h (f a) + End.h (f b)) φ = _
      rw [comp_add_left, comp_add_right, hf, hf]
    exact c (((hf _).trans (by rw [map_add]; rfl)).trans e.symm)
  let i' : O →+* End X' := RingHom.mk' ⟨⟨f, m1⟩, mm⟩ ma
  exact ⟨X', i', φ, ψ, N, hN, fun b => (hf b).symm, e1, e2, hs, hk⟩

end LevelGroupActionPolarization

theorem levelGroupAction_holds : Act :=
  Act_of bcEx_holds LevelGroupActionPolarization.quot_holds LevelGroupActionPolarization.rosatiPullbackIsogeny_holds LevelGroupActionPolarization.pullPos_holds LevelGroupActionPolarization.pullPair_holds

end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.GoodReductionCriterion₂
open AbS UnitaryShimuraModels.Cl AlgebraicGeometry.Polarisation AlgebraicGeometry.PolarisedAbelianScheme
open scoped MonoidalCategory

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
section
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {g : ℕ} {Y : AbS O g} {X : AbS K g} {q : X.A ⟶ Y.A} (hb : IsBC (algebraMap O K) Y X q)
include hb
theorem ext_act {Λ : Type} [Ring Λ] (ι : Λ →+* End X) :
    ∃ ι' : Λ →+* End Y, ∀ b, Hom.m (End.h (ι b)) ≫ q = q ≫ Hom.m (End.h (ι' b)) := by
  obtain ⟨act, ha, hq⟩ := neron_act (NeronModelPropertyBundle.of_abelianSchemePropertyBundle O K Y.bundle) Y.L X
    hb.pb (isAdditiveOnPoints_of_isBaseChange hb) ι
  let a : Λ → End Y := fun b => ⟨act b, fun t x y => Subtype.ext (ha.hm b t x y _ _ rfl rfl)⟩
  exact ⟨RingHom.mk' ⟨⟨a, Hom.ext' ha.one⟩, fun b b' => Hom.ext' (ha.mul b b')⟩
    fun b b' => Subtype.ext (ha.add b b'), fun b => (hq b).symm⟩
theorem ext_pt : ∃ e : X.Pt (𝟙 _) →+ Y.Pt (𝟙 _), ∀ x, x.1 ≫ q = spm (algebraMap O K) ≫ (e x).1 := by
  have p : IsPullback (spm (algebraMap O K)) (𝟙 _) (𝟙 _) (spm (algebraMap O K)) := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨h1, h2⟩ := neron (NeronModelPropertyBundle.of_abelianSchemePropertyBundle O K Y.bundle) (𝟙 _) p
  choose e he using fun x : X.Pt (𝟙 _) => h1 (x.1 ≫ q) (by rw [Category.assoc, hb.pb.w, ← Category.assoc, x.2])
  let r : Y.Pt (𝟙 _) →+ Y.Pt (spm (algebraMap O K)) := Pt.res Y _ (Category.comp_id _)
  let β := Obj.pu hb (𝟙 _) _ (Category.id_comp _)
  have h : ∀ x, r (e x) = β x := fun x => Subtype.ext (he x)
  refine ⟨AddMonoidHom.mk' e fun x y => h2 _ _ (congrArg Subtype.val (?_ : r _ = r _)), fun x => (he x).symm⟩
  rw [h, map_add, ← h, ← h]
  exact (map_add r _ _).symm
theorem lIso_pb_descend {a b : Y.A ⟶ Y.A} {a' b' : X.A ⟶ X.A} (ha : a' ≫ q = q ≫ a) (hb' : b' ≫ q = q ≫ b)
    {M : Y.A.Modules} {M' : X.A.Modules} (hM : Inv M) (hM' : Inv M') (e : Nonempty (pb q M ≅ M'))
    (h : LocallyIsomorphicOnBase X (pb a' M') (pb b' M')) : LocallyIsomorphicOnBase Y (pb a M) (pb b M) := by
  refine LocIsoOnBase.of_pullback_of_isPullback_of_injective _ (IsFractionRing.injective O K) Y.L Y.bundle _ _
    (invertible_pullback _ hM) (invertible_pullback _ hM) q hb.pb ((locIso_iff _ (invertible_pullback _ (invertible_pullback _ hM)) (invertible_pullback _ (invertible_pullback _ hM))).2 ?_)
  have h2 := (locIso_iff _ (invertible_pullback _ hM') (invertible_pullback _ hM')).1 h
  rw [cl_pullback₂ _ hM', cl_pullback₂ _ hM', ← (cl_eq (h := invertible_pullback q hM) (h' := hM')).2 e, cl_pullback₂ _ hM, picPullback_comp, picPullback_comp, ha,
    hb'] at h2
  rwa [cl_pullback₂ _ (invertible_pullback _ hM), cl_pullback₂ _ (invertible_pullback _ hM), cl_pullback₂ _ hM, cl_pullback₂ _ hM, picPullback_comp, picPullback_comp]
end

theorem exists_object_extension_valuationRing {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] (u : NaiveModuliObject₂ i K) (Y : AbS O D.g) (q : u.X.A ⟶ Y.A) (hn : IsUnit (i.n : O))
    (ht : IsUnit (i.t : O)) (hb : IsBC (algebraMap O K) Y u.X q) (M₀ : u.X.A.Modules) (h₀ : Inv M₀)
    (hK : KernelTrivial u.X.f u.X.L M₀) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : K →+* Ω)
    (hp : 0 < Scheme.Modules.geomFibreH0Finrank u.X.f M₀ Ω s) (e : Nonempty (u.u.pol ≅ tp M₀ i.t)) :
    ∃ (v : NaiveModuliObject₂ i O) (q' : u.X.A ⟶ v.X.A), v.IsNaiveObjectBaseChange₂ (algebraMap O K) u q' := by
  obtain ⟨M, hM, ⟨ε⟩⟩ := AbelianSchemePropertyBundle.exists_isInvertible_pullback_iso_of_isDiscreteValuationRing O K
    Y.f Y.bundle u.X.f q hb.pb M₀ h₀
  have hKY : KernelTrivial Y.f Y.L M := by
    refine Y.bundle.kernelTrivial_of_kernelTrivial_baseChange_field_of_isLocalRing Y.L M hM K ?_
    have hb' := isBaseChange_pullback_fst Y (algebraMap O K)
    let w := hb.pb.lift _ _ hb'.pb.w
    have hw : w ≫ q = pullback.fst _ _ := hb.pb.lift_fst _ _ _
    have hb2 : IsBC (RingHom.id K) u.X (bcP Y (algebraMap O K)) w := hb.cancel (by rw [hw]; exact hb')
      (by rw [AbS.specMap_id₁₀, Category.comp_id]; exact hb.pb.lift_snd _ _ _)
    exact kernelTrivial_of_iso K _ _ _ _ ((Scheme.Modules.pullback w).mapIso ε.symm ≪≫
      (Scheme.Modules.pullbackComp w q).app M ≪≫ (Scheme.Modules.pullbackCongr hw).app M) (kernelTrivial_pb hb2 h₀ hK)
  have hpY : Pos Y M := fun k' _ _ sk =>
    Y.bundle.geomFibreH0Finrank_pos_of_pos_of_injective_of_isDomain Y.L M hM Ω (s.comp (algebraMap O K))
      (s.injective.comp (IsFractionRing.injective O K)) (by
        rwa [← Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback _ Y.f u.X.f q hb.pb M M₀ ε Ω s]) k' sk
  have hL : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  have eL : Nonempty (pb q (tp M i.t) ≅ u.u.pol) := (cl_eq (h := invertible_pullback _ (invertible_tensorPower hM _)) (h' := hL)).1 (by
    rw [(cl_eq (h := hL) (h' := invertible_tensorPower h₀ _)).2 e, cl_pullback₂ _ (invertible_tensorPower hM _), cl_tensorPower hM, cl_tensorPower h₀, map_nsmul,
      ← (cl_eq (h := invertible_pullback q hM) (h' := h₀)).2 ⟨ε⟩, cl_pullback₂ _ hM])
  obtain ⟨ι, hι⟩ := ext_act hb u.ι
  obtain ⟨π, hπ⟩ := ext_pt hb
  have hπi : Function.Injective π := fun x y h => Subtype.ext (hb.pb.hom_ext (by rw [hπ, hπ, h]) (x.2.trans y.2.symm))
  let P₀ : Fin (2 * D.g) → u.X.Pt (𝟙 _) := u.u.P
  have hP : ∀ j, i.n • π (P₀ j) = 0 := fun j => by
    rw [← map_nsmul, show i.n • P₀ j = 0 from u.u.P_torsion j, map_zero]
  have hlev := level Y i.n hn (fun j => π (P₀ j)) hP fun c c' h => by
    refine u.u.P_indep Ω s c c' ?_
    let r : u.X.Pt (𝟙 _) →+ u.X.Pt (spm s) := Pt.res u.X (spm s) (Category.comp_id _)
    have h' : ∑ j, (c j : ℕ) • P₀ j = ∑ j, (c' j : ℕ) • P₀ j := hπi (by simpa only [map_sum, map_nsmul] using h)
    refine (finComb_eq u.X _ (fun j => r (P₀ j)) _).trans (Eq.trans ?_ (finComb_eq u.X _ (fun j => r (P₀ j)) _).symm)
    have := congrArg r h'
    simp only [map_sum, map_nsmul] at this
    exact this
  let U : PolarisedAbelianScheme D.g (i.t ^ D.g - 1 + 1) i.n O :=
    { A := Y.A, f := Y.f, L := Y.L, comm := Y.comm, bundle := Y.bundle, dim_fibre := Y.dim
      P := fun j => π (P₀ j), P_torsion := hP
      P_indep := fun k' _ _ sk _ _ h => (hlev k' sk).1 h
      P_span := fun k' _ _ sk Q hQ => (hlev k' sk).2 Q hQ
      pol := tp M i.t, pol_isInvertible := invertible_tensorPower hM _
      pol_veryAmple := closedImmersionBySections_tensorPower hM hKY hpY _ i.ht
      pol_finrank := fun k' _ _ sk => geomFibreH0Finrank_tensorPower hM hKY hpY _ (NeZero.pos _) k' sk }
  have hneg : negMor u.X.f u.X.L ≫ q = q ≫ negMor Y.f Y.L := by
    let β := Obj.pu hb u.X.f _ hb.pb.w.symm
    let r : Y.Pt Y.f →+ Y.Pt (q ≫ Y.f) := Pt.res Y q rfl
    have : β (idPt u.X.f) = r (idPt Y.f) := Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    exact congrArg Subtype.val ((map_neg β _).trans ((congrArg Neg.neg this).trans (map_neg r _).symm))
  have hsym : IsSymmetric Y.f Y.L (tp M i.t) := by
    have := lIso_pb_descend hb hneg ((Category.id_comp q).trans (Category.comp_id q).symm) (invertible_tensorPower hM i.t) hL eL
      ((LocIsoOnBase.equivalence _).trans u.nrm.1 (LevelStructurePoints.locIso _ ((Scheme.Modules.pullbackId _).app _).symm))
    exact (LocIsoOnBase.equivalence _).trans this (LevelStructurePoints.locIso _ ((Scheme.Modules.pullbackId _).app _))
  refine ⟨{ u := U
            theta := thetaTypeLocally_tensorPower U M hM hKY i.hn hn ht rfl hsym
            ι := ι
            nrm := ⟨hsym, lIso_pb_descend hb (hι _) (hι _) (invertible_tensorPower hM i.t) hL eL u.nrm.2⟩
            ros := RelativeGroupLaw.rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing O K
              Y.f Y.L Y.comm Y.bundle u.X.f u.X.L q hb.pb hb.add _ _ _ _ hι star _ (invertible_tensorPower hM _) _ eL u.ros
            Q := fun r => π (u.Q r)
            Q_tors := fun r => (map_nsmul π _ _).symm.trans (by rw [u.Q_tors, map_zero]; rfl) },
    q, hb, hι, eL, fun j => hπ _, fun r => hπ _⟩

theorem exact_root {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (u : NaiveModuliObject₂ i Ω) (K : KEq u.X u.u.pol i.t) :
    ∃ M : u.X.A.Modules, Inv M ∧ KernelTrivial u.X.f u.X.L M ∧ Pos u.X M ∧ Nonempty (u.u.pol ≅ tp M i.t) := by
  have hL : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  have ht : 0 < i.t := NeZero.pos _
  obtain ⟨c1, c2, c3, c4, -⟩ := clCalc_of_bcEx bcEx_holds Ω D.g D.g u.X u.X
  obtain ⟨r1, r2, -, -, r5⟩ := rosatiCalculus_of_clCalc (clCalc_of_bcEx bcEx_holds) Ω D.g u.X D.O u.ι
  obtain ⟨r5, r6, r7⟩ := r5 D.a D.t₀ D.a.2 D.odd D.a_tr
  obtain ⟨M₀, h₀, e₀⟩ := RosatiCalculusLemmas.root i.t u.u.pol hL ht fun x => (K Ω x).2
  have ro := (r2 _ _ h₀ ht).1 (r1 _ _ hL (invertible_tensorPower h₀ _) e₀ u.ros)
  obtain ⟨M, hM, e, hn⟩ := r7 M₀ h₀ ro
  have e' : SameCl u.X u.u.pol (tp M i.t) :=
    c1.trans (x := ⟨_, hL⟩) (y := ⟨_, invertible_tensorPower h₀ _⟩) (z := ⟨_, invertible_tensorPower hM _⟩) e₀ ((c4 _ _ _ h₀ hM ht).2 e)
  have K1 : KEq u.X M 1 := RosatiCalculusLemmas.keq 1 hM one_pos fun x => by
    obtain ⟨y, rfl⟩ := RosatiCalculusLemmas.exists_nsmul_eq_point₃ i.t ht x
    rw [one_smul, ← K Ω y]
    exact (RosatiCalculusLemmas.memKernel_iff_nsmul_of_sameCl hL hM e' y).symm
  have hp : Pos u.X u.u.pol := fun k' _ _ sk => (Nat.succ_pos _).trans_eq (u.u.pol_finrank k' sk).symm
  exact ⟨M, hM, LevelStructurePoints.ktriv K1, (RosatiCalculusLemmas.pos_root _ _ hL hM ht ht K e').1 hp,
    (locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 (r5 _ _ hL (invertible_tensorPower hM _) e' u.nrm (r6 _ _ hM hn))⟩

theorem extObj (ob : ModuliObjectBaseChange) : ExtObj := by
  intro k _ _ D i O _ _ _ _ K _ _ _ u Y gY hn ht hb hK
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective O K)
  let Ω := AlgebraicClosure K
  have hL : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  obtain ⟨w, gw, hw⟩ := (ob k D K Ω (algebraMap K Ω)).1 i u
  have hLw : Inv (A := w.X.A) w.u.pol := w.u.pol_isInvertible
  obtain ⟨M, hM, hMK, hMp, eM⟩ := exact_root w (Obj.kEq_of_isBC_of_lIso hw.1 hL hLw (locIso_of_iso _ hw.2.2.1) hK)
  haveI := u.X.bundle.proper
  let c := hw.1.pb.isoPullback
  obtain ⟨F, hF, N, hN, hcomp⟩ :=
    Scheme.Modules.exists_intermediateField_isInvertible_nonempty_pullback_iso_of_isAlgebraic K Ω u.X.f
      (pb c.inv M) (invertible_pullback _ hM)
  obtain ⟨u', g₁, hu'⟩ := (ob k D K F (algebraMap K F)).1 i u
  have hL' : Inv (A := u'.X.A) u'.u.pol := u'.u.pol_isInvertible
  let c' := hu'.1.pb.isoPullback
  have hs : spm (algebraMap K Ω) = spm (algebraMap F Ω) ≫ spm (algebraMap K F) := by
    rw [← AbS.specMap_comp₂₈, ← IsScalarTower.algebraMap_eq]
  let a : w.X.A ⟶ u'.X.A := hu'.1.pb.lift gw (w.X.f ≫ spm (algebraMap F Ω)) (by rw [hw.1.pb.w, hs, Category.assoc])
  have a1 : a ≫ g₁ = gw := hu'.1.pb.lift_fst _ _ _
  have a2 : a ≫ u'.X.f = _ := hu'.1.pb.lift_snd _ _ _
  have ha : IsBC (algebraMap F Ω) u'.X w.X a :=
    hu'.1.cancel (by rw [a1, ← IsScalarTower.algebraMap_eq]; exact hw.1) a2
  have eN := hcomp (c.inv ≫ a ≫ c'.hom)
    (by rw [Category.assoc, Category.assoc, hu'.1.pb.isoPullback_hom_fst, a1, hw.1.pb.isoPullback_inv_fst])
    (by rw [Category.assoc, Category.assoc, hu'.1.pb.isoPullback_hom_snd, a2, hw.1.pb.isoPullback_inv_snd_assoc])
  have h₀ : Inv (pb c'.hom N) := invertible_pullback _ hN
  have e1 : pbc a (cl _ h₀) = cl M hM := by
    have := congrArg (pbc c.hom) ((cl_eq (h := invertible_pullback _ hN) (h' := invertible_pullback _ hM)).2 eN)
    rwa [cl_pullback₂ _ hN, cl_pullback₂ _ hM, picPullback_comp, picPullback_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id, picPullback_id, ← picPullback_comp] at this
  obtain ⟨ε⟩ := (cl_eq (h := invertible_pullback a h₀) (h' := hM)).1 e1
  have eL : Nonempty (u'.u.pol ≅ tp (pb c'.hom N) i.t) := by
    refine (locIsoOnBase_iff_nonempty_iso_of_field u'.X.f _ _).1
      (LocIsoOnBase.of_pullback_of_isPullback_of_injective _ (algebraMap F Ω).injective u'.X.L u'.X.bundle _ _ hL'
        (invertible_tensorPower h₀ _) a ha.pb (locIso_of_iso _ ((cl_eq (h := invertible_pullback _ hL') (h' := invertible_pullback _ (invertible_tensorPower h₀ _))).1 ?_)))
    rw [cl_pullback₂ _ hL', cl_pullback₂ _ (invertible_tensorPower h₀ _), cl_tensorPower h₀, map_nsmul, e1, ← cl_tensorPower hM _ (invertible_tensorPower hM _),
      ← (cl_eq (h := hLw) (h' := invertible_tensorPower hM _)).2 eM, ← (cl_eq (h := invertible_pullback _ hL) (h' := hLw)).2 hw.2.2.1,
      ← (cl_eq (h := invertible_pullback _ hL) (h' := hL')).2 hu'.2.2.1, cl_pullback₂ _ hL, cl_pullback₂ _ hL, picPullback_comp, a1]
  letI : Algebra O F := ((algebraMap K F).comp (algebraMap O K)).toAlgebra
  haveI : IsScalarTower O K F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨O', _, _, _, _, _, _, _, hloc, -⟩ :=
    IsDiscreteValuationRing.exists_isDiscreteValuationRing_isFractionRing_faithfullyFlat_of_finiteDimensional O K F
  have hc : (algebraMap K F).comp (algebraMap O K) = (algebraMap O' F).comp (algebraMap O O') :=
    IsScalarTower.algebraMap_eq O O' F
  obtain ⟨Y', gY', hY'⟩ := bcEx_holds O O' (algebraMap O O') _ Y
  have hb2 := hb.comp hu'.1
  rw [hc] at hb2
  let q : u'.X.A ⟶ Y'.A := hY'.pb.lift (g₁ ≫ gY) (u'.X.f ≫ spm (algebraMap O' F))
    (by rw [hb2.pb.w, AbS.specMap_comp₂₈, Category.assoc])
  have hq : IsBC (algebraMap O' F) Y' u'.X q :=
    hY'.cancel (by rw [show q ≫ gY' = _ from hY'.pb.lift_fst _ _ _]; exact hb2) (hY'.pb.lift_snd _ _ _)
  obtain ⟨v, g₂, hv⟩ := exists_object_extension_valuationRing u' Y' q (by simpa using hn.map (algebraMap O O'))
    (by simpa using ht.map (algebraMap O O')) hq _ h₀
    (kernelTrivial_of_kernelTrivial_pullback_of_isPullback_of_field F Ω _ _ _ w.X.L a ha.pb ha.add _ h₀
      (kernelTrivial_of_iso Ω _ _ _ _ ε.symm hMK)) (algebraMap F Ω) (by
        have := hMp Ω (RingHom.id Ω)
        rwa [Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback _ u'.X.f w.X.f a ha.pb _ M ε Ω (RingHom.id Ω),
          RingHom.id_comp] at this) eL
  exact ⟨O', F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    algebraMap O O', hloc, algebraMap K F, v, u', g₁, g₂, hc, hu', hv⟩
end GoodReductionCriterion₂
theorem objectExtension_of_baseChange (ob : ModuliObjectBaseChange) : ExtObj := GoodReductionCriterion₂.extObj ob
end UnitaryShimuraModels
end
end
section
namespace UnitaryShimuraModels
theorem goodRed_holds₂ : GoodRed := goodRed_of_specialProper_of_degCen specialProper_holds degCen_holds bcEx_holds bcHom_holds
theorem objectExtension_holds : ExtObj := objectExtension_of_baseChange (moduliObjectBaseChange_of_homBaseChange bcEx_holds bcHom_holds)
end UnitaryShimuraModels
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelAssembly
open ShimuraModelExistence
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {K K' : Type} [Field K] [Field K']
  [Algebra K K'] {s₀ : 𝓞 k →+* K} (S : Sh i s₀)

theorem isReduced_pullback_baseChange [CharZero K] : IsReduced (pullback S.c (pullback.fst S.π (spm (algebraMap K K')))) := by
  have := S.red
  have := S.cl
  have := locallyOfFiniteType_of_qProj S.π S.qp
  have hl : LocallyOfFiniteType S.f := inferInstance
  have g := geometricallyReduced_of_isReduced_of_charZero K S.f
  have h := (geometricallyReduced_iff _).1 g
  have h1 : IsReduced (pullback S.f (spm (algebraMap K K'))) := pullback_of_geometrically h K' _
  exact isReduced_of_isOpenImmersion (isPullback_localization S K').isoPullback.hom

def fldSh [CharZero K] : Sh i ((algebraMap K K').comp s₀) where
  toMod := locMod S K' qProjBC
  X := pullback S.c (pullback.fst S.π (spm (algebraMap K K')))
  c := pullback.snd _ _
  cl := MorphismProperty.of_isPullback (P := @IsClosedImmersion) (IsPullback.of_hasPullback _ _) S.cl
  flat := MorphismProperty.of_isPullback (P := @Flat) (isPullback_localization S K') S.flat
  red := isReduced_pullback_baseChange S
  adm := fun {Ω} _ _ _ s u hs => by
    refine Iff.trans ?_ (S.adm (s.comp (algebraMap K K')) u (hs.comp (algebraMap K K').injective))
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x ≫ pullback.fst _ _, ?_⟩
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact (congrArg (· ≫ pullback.fst S.π (spm (algebraMap K K'))) hx).trans (locMod_pt_fst S K' qProjBC s u)
    · rintro ⟨x, hx⟩
      exact ⟨pullback.lift x ((locMod S K' qProjBC).pt s u) (by rw [hx]; exact (locMod_pt_fst S K' qProjBC s u).symm),
        pullback.lift_snd _ _ _⟩
  opn := by
    obtain ⟨U, hU⟩ := S.opn
    refine ⟨(pullback.fst S.π (spm (algebraMap K K'))) ⁻¹ᵁ U, fun x hx => ?_⟩
    have hgen : (S.π.base ((pullback.fst S.π (spm (algebraMap K K'))).base x)).asIdeal = ⊥ := by
      have h1 : S.π.base ((pullback.fst S.π (spm (algebraMap K K'))).base x) =
          (spm (algebraMap K K')).base ((pullback.snd S.π (spm (algebraMap K K'))).base x) := pt_cond _ _ x
      rw [h1]
      change Ideal.comap (algebraMap K K') _ = ⊥
      change ((pullback.snd S.π (spm (algebraMap K K'))).base x).asIdeal = ⊥ at hx
      rw [hx]; exact Ideal.comap_bot_of_injective _ (algebraMap K K').injective
    change (pullback.fst S.π (spm (algebraMap K K'))).base x ∈ U ↔ _
    rw [hU _ hgen]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := S.c) y x hy
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(pullback.fst S.c (pullback.fst S.π (spm (algebraMap K K')))).base z, pt_cond _ _ z⟩

theorem comp_dim {K K' : Type} [Field K] [Field K'] (σ : K →+* K') {X X' : SmallScheme₄} (f : X ⟶ Sp K)
    [LocallyOfFiniteType f] (f' : X' ⟶ Sp K') (j : X' ⟶ X) (hp : IsPullback j f' f (spm σ)) (n : ℕ)
    (h : ∀ Z ∈ irreducibleComponents X', (n : WithBot ℕ∞) ≤ topologicalKrullDim Z) :
    ∀ Z ∈ irreducibleComponents X, (n : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
  intro Z hZ
  have hZi : IsIrreducible Z := hZ.1
  have hZc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  let η := hZi.genericPoint
  have hη : closure ({η} : Set X) = Z := by
    have := hZi.isGenericPoint_genericPoint_closure.def
    rwa [hZc.closure_eq] at this
  letI : Algebra K K' := σ.toAlgebra
  have hsurj : Surjective j := by
    have hf : (CommRingCat.ofHom σ).hom.FaithfullyFlat :=
      (RingHom.faithfullyFlat_algebraMap_iff (R := K) (S := K')).2 inferInstance
    obtain ⟨-, h2⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom σ)).2 hf
    exact MorphismProperty.of_isPullback hp.flip h2
  obtain ⟨x', hx'⟩ := hsurj.surj η
  let Z' := irreducibleComponent x'
  have hZ' : Z' ∈ irreducibleComponents X' := irreducibleComponent_mem_irreducibleComponents x'
  have hZ'i : IsIrreducible Z' := hZ'.1
  have hZ'c : IsClosed Z' := isClosed_of_mem_irreducibleComponents Z' hZ'
  let ξ := hZ'i.genericPoint
  have hξ : closure ({ξ} : Set X') = Z' := by
    have := hZ'i.isGenericPoint_genericPoint_closure.def
    rwa [hZ'c.closure_eq] at this
  have hsp : ξ ⤳ x' := by
    rw [specializes_iff_mem_closure, hξ]; exact mem_irreducibleComponent
  have hsp2 : j.base ξ ⤳ η := by
    rw [← hx']; exact hsp.map j.continuous
  have hZeq : closure ({j.base ξ} : Set X) = Z := by
    have h1 : Z ⊆ closure ({j.base ξ} : Set X) := by
      rw [← hη]; exact hsp2.closure_subset
    exact (hZ.2 (isIrreducible_singleton.closure) h1).antisymm h1
  have d := krullDim_closure_baseChange_le σ f f' j hp ξ
  rw [hξ, hZeq] at d
  exact (h Z' hZ').trans d
end ShimuraModelAssembly

theorem shimuraFieldBaseChange_holds : ShField := by
  intro k _ _ D i K K' _ _ _ σ s₀ S hs
  letI : Algebra K K' := σ.toAlgebra
  have := S.cl
  have := ShimuraModelExistence.locallyOfFiniteType_of_qProj S.π S.qp
  have hl : LocallyOfFiniteType S.f := inferInstance
  refine ⟨ShimuraModelAssembly.fldSh S, pullback.fst _ _, pullback.fst _ _, ShimuraModelExistence.isPullback_localization S K', pullback.condition,
    fun T _ s u => ShimuraModelExistence.locMod_pt_fst S K' ShimuraModelExistence.qProjBC s u, fun n h => ?_⟩
  exact ShimuraModelAssembly.comp_dim σ S.f _ _ (ShimuraModelExistence.isPullback_localization S K') n h
end UnitaryShimuraModels
end
end
section
namespace UnitaryShimuraModels.Done
theorem clCalc : ClCalc := clCalc_of_bcEx bcEx_holds
theorem clRigid : ClRigid := clRigid_of_bcEx bcEx_holds
theorem rosCalc : RosatiCalculus := rosatiCalculus_of_clCalc clCalc
theorem homExt : HomExt := homExt_of_bcEx bcEx_holds
theorem moduliObjectBaseChange_holds : ModuliObjectBaseChange := moduliObjectBaseChange_of_homBaseChange bcEx_holds bcHom_holds
theorem modEx : ModEx := moduliSchemeExists_of_hypotheses bcHom_holds isogOf_holds
theorem relCalc : RelCalc := relCalc_holds rigid_holds₂ isogOf_holds factor_holds clCalc rosCalc
theorem entry : Entry := exists_levelImage_of_rosatiCalculus₂ rosCalc
theorem levelStructureCalculus_holds₂ : LevelStructureCalculus := levelStructureCalculus_of_baseChange bcEx_holds relCalc
theorem act : Act := levelGroupAction_holds
theorem shEx : ShEx := shimuraModel_exists modEx moduliObjectBaseChange_holds injectiveDescent_holds admClopen_holds levelStructureCalculus_holds₂ clos_holds
theorem shProj : ShProj := shProj_of_goodRed_of_levelStructureCalculus val_holds₂ goodRed_holds₂ objectExtension_holds moduliObjectBaseChange_holds levelStructureCalculus_holds₂ injectiveDescent_holds bcPt_holds
theorem heckeFull : HeckeFull :=
  heckeFullLevel_of_hypotheses bcEx_holds bcHom_holds isogOf_holds factor_holds moduliObjectBaseChange_holds relCalc act entry levelStructureCalculus_holds₂
theorem heckeMap_of (ef : EtFor) : HeckeMap :=
  heckeMap_of_shimuraModelExists ef heckeFull etTrick_holds glue_holds₂ relCalc act entry levelStructureCalculus_holds₂ shEx
theorem isogenyDeterminedByVisibleKernel_holds : IsogenyDeterminedByVisibleKernel := fact0_of_factor_of_isogOf factor_holds isogOf_holds clCalc rosCalc locAlg_holds
theorem towerPointCalculus_holds : TowerPointCalculus := towerPointCalculus_holds₂ moduliObjectBaseChange_holds relCalc act entry clRigid bcHom_holds rigid_holds₂ lieD_holds lieBC_holds
theorem lieScalEx : LieScalEx := lieScalEx_of_lieD lieD_holds
end UnitaryShimuraModels.Done
end
