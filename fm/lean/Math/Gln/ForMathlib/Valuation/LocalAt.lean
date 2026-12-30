import Gln.ForMathlib.CommutativeAlgebra.Localization.UnitIn
import Gln.ForMathlib.Valuation.Place.Chevalley
import Gln.ForMathlib.Valuation.ZariskiRiemann.Compact
import Gln.ForMathlib.Valuation.Extension.Basic
import Gln.ForMathlib.Valuation.IntegralClosure.Normalization

theorem ValuationSubring.ne_zero_of_valuation_eq_one {K : Type*} [Field K] {O : ValuationSubring K}
    {a : K} (ha : O.valuation a = 1) : a ≠ 0 :=
  O.valuation.ne_zero_iff.1 (ne_zero_of_eq_one ha)

namespace FunctionField

open ValuationSubring (ne_zero_of_valuation_eq_one)

section Ring

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]
  {A B R : Subalgebra k K} {O : ValuationSubring K}

theorem adjoin_subset_iff (hO : O.IsOver k) {w : Set K} :
    (Algebra.adjoin k w : Set K) ⊆ O ↔ w ⊆ O :=
  Algebra.adjoin_le_iff (S := hO.toSubalgebra)

theorem ne_top_of_valuation_lt_one {q : K} (hq₀ : q ≠ 0) (hq : O.valuation q < 1) : O ≠ ⊤ := by
  rintro rfl
  exact hq.ne (ValuationSubring.valuation_top_eq_one_iff.2 hq₀)

theorem Dominates.isUnitIn_iff_valuation_eq_one (h : Dominates O R) {a : K} (ha : a ∈ R) :
    IsUnitIn R a ↔ O.valuation a = 1 :=
  ⟨fun hR => hR.valuation_eq_one h.subset,
    fun hO => ⟨ne_zero_of_valuation_eq_one hO, ha, h.inv_mem a ha hO⟩⟩

theorem Dominates.isUnit_of_valuation_eq_one (h : Dominates O R) {a : R}
    (ha : O.valuation (a : K) = 1) : IsUnit a :=
  isUnitIn_iff_isUnit.1 ((h.isUnitIn_iff_valuation_eq_one a.2).2 ha)

theorem Dominates.mem_of_inv_mem (h : Dominates O R) {a : K} (haO : a ∈ O) (ha : a⁻¹ ∈ R) :
    a ∈ R := by
  obtain rfl | ha₀ := eq_or_ne a 0
  · exact zero_mem R
  have unit : O.valuation a = 1 := O.valuation_eq_one_iff_mem_and_inv_mem.2 ⟨ha₀, haO, h.subset ha⟩
  simpa using h.inv_mem _ ha (by simp [unit])

theorem Dominates.valuation_lt_one_iff_not_isUnitIn (h : Dominates O R) {a : K} (ha : a ∈ R) :
    O.valuation a < 1 ↔ ¬IsUnitIn R a := by
  rw [h.isUnitIn_iff_valuation_eq_one ha, ((O.valuation_le_one_iff a).2 (h.subset ha)).lt_iff_ne]

theorem Dominates.dominates_iff (h : Dominates O R) {O' : ValuationSubring K} :
    Dominates O' R ↔ ∀ a ∈ R, a ∈ O' ∧ (O.valuation a < 1 → O'.valuation a < 1) := by
  refine ⟨fun h' a ha => ⟨h'.subset ha, fun small => ?_⟩,
    fun h' => ⟨fun a ha => (h' a ha).1, fun a ha unit => h.inv_mem a ha ?_⟩⟩
  · rwa [h'.valuation_lt_one_iff_not_isUnitIn ha, ← h.valuation_lt_one_iff_not_isUnitIn ha]
  · exact ((O.valuation_le_one_iff a).2 (h.subset ha)).eq_of_not_lt
      fun small => ((h' a ha).2 small).ne unit

theorem Dominates.isLocalRing (h : Dominates O R) : IsLocalRing R := by
  let f : R →+* O := R.val.toRingHom.codRestrict O fun a => h.subset a.2
  have : IsLocalHom f :=
    ⟨fun a ha => h.isUnit_of_valuation_eq_one ((O.valuation_eq_one_iff (f a)).mp ha)⟩
  exact f.domain_isLocalRing

theorem Dominates.mem_maximalIdeal_iff [IsLocalRing R] (h : Dominates O R) {a : R} :
    a ∈ IsLocalRing.maximalIdeal R ↔ O.valuation (a : K) < 1 :=
  ((h.valuation_lt_one_iff_not_isUnitIn a.2).trans isUnitIn_iff_isUnit.not).symm

theorem mem_localAt {a : K} : a ∈ localAt A O ↔ ∃ s ∈ A, O.valuation s = 1 ∧ s * a ∈ A :=
  Iff.rfl

theorem le_localAt (A : Subalgebra k K) (O : ValuationSubring K) : A ≤ localAt A O :=
  fun a ha => mem_localAt.2 ⟨1, one_mem A, map_one _, by rwa [one_mul]⟩

theorem subset_localAt_adjoin {s : Set K} : s ⊆ localAt (Algebra.adjoin k s) O :=
  Algebra.subset_adjoin.trans (le_localAt _ O)

theorem localAt_subset {S : Type*} [SetLike S K] [MulMemClass S K] {D : S}
    (subset : (A : Set K) ⊆ D)
    (inverses : ∀ s ∈ A, O.valuation s = 1 → s⁻¹ ∈ D) : (localAt A O : Set K) ⊆ D := by
  rintro a ⟨s, hs, unit, cleared⟩
  simpa [ne_zero_of_valuation_eq_one unit] using mul_mem (inverses s hs unit) (subset cleared)

theorem isUnitIn_localAt_of_valuation_eq_one {a : K} (ha : a ∈ localAt A O)
    (unit : O.valuation a = 1) : IsUnitIn (localAt A O) a := by
  have ne := ne_zero_of_valuation_eq_one unit
  have ⟨s, hs, s_unit, cleared⟩ := ha
  exact ⟨ne, ha, s * a, cleared, by simp [s_unit, unit], by simpa [ne]⟩

theorem inv_mem_localAt {s : K} (hs : s ∈ A) (hO : O.valuation s = 1) : s⁻¹ ∈ localAt A O :=
  (isUnitIn_localAt_of_valuation_eq_one (le_localAt A O hs) hO).inv_mem

theorem localAt_le_localAt (h : A ≤ localAt B O) : localAt A O ≤ localAt B O :=
  localAt_subset h fun _ hs unit ↦ (isUnitIn_localAt_of_valuation_eq_one (h hs) unit).inv_mem

theorem localAt_mono (hAB : A ≤ B) (O : ValuationSubring K) : localAt A O ≤ localAt B O :=
  localAt_le_localAt (hAB.trans (le_localAt B O))

theorem dominates_localAt (hA : (A : Set K) ⊆ O) : Dominates O (localAt A O) where
  subset := localAt_subset hA fun s _ unit ↦ O.mem_of_valuation_le_one _ (by simp [unit])
  inv_mem _ ha unit := (isUnitIn_localAt_of_valuation_eq_one ha unit).inv_mem

theorem Dominates.localAt_eq (h : Dominates O R) : localAt R O = R :=
  le_antisymm (localAt_subset subset_rfl h.inv_mem) (le_localAt R O)

noncomputable instance : Algebra A (localAt A O) :=
  (Subalgebra.inclusion (le_localAt A O)).toAlgebra

instance : IsScalarTower A (localAt A O) K := .of_algebraMap_eq fun _ => rfl

instance : IsScalarTower k A (localAt A O) := .of_algebraMap_eq fun _ => rfl

instance isLocalization_localAt_valuation_eq_one (A : Subalgebra k K) (O : ValuationSubring K) :
    IsLocalization ((MonoidHom.mker O.valuation).comap A.val) (localAt A O) := by
  refine (isLocalization_iff _ _).mpr ⟨fun s ↦ ?_, fun x ↦ ?_, fun {a b} hab ↦ ?_⟩
  · exact isUnitIn_iff_isUnit.mp (isUnitIn_localAt_of_valuation_eq_one (le_localAt A O s.1.2) s.2)
  · obtain ⟨s, hsA, hs, hsx⟩ := mem_localAt.mp x.2
    exact ⟨(⟨s * x, hsx⟩, ⟨⟨s, hsA⟩, hs⟩), Subtype.ext (mul_comm (x : K) s)⟩
  · exact ⟨1, by rw [Subalgebra.inclusion_injective (le_localAt A O) hab]⟩

theorem exists_forall_mul_mem {S : Set K} (hS : S.Finite) (h : S ⊆ localAt A O) :
    ∃ s ∈ A, O.valuation s = 1 ∧ ∀ a ∈ S, s * a ∈ A := by
  have := hS.to_subtype
  obtain ⟨⟨s, unit⟩, integral⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((MonoidHom.mker O.valuation).comap A.val) fun a : S ↦ (⟨a, h a.2⟩ : localAt A O)
  refine ⟨s, s.2, unit, fun a ha ↦ ?_⟩
  obtain ⟨b, eq⟩ := integral ⟨a, ha⟩
  have cleared : (b : K) = s * a := congrArg Subtype.val eq
  exact cleared ▸ b.2

instance [Algebra.FormallySmooth k A] : Algebra.FormallySmooth k (localAt A O) :=
  have : Algebra.FormallySmooth A (localAt A O) :=
    .of_isLocalization ((MonoidHom.mker O.valuation).comap A.val)
  .comp k A _

instance [Algebra.EssFiniteType k A] : Algebra.EssFiniteType k (localAt A O) :=
  have : Algebra.EssFiniteType A (localAt A O) :=
    .of_isLocalization _ ((MonoidHom.mker O.valuation).comap A.val)
  .comp k A _

instance [IsFractionRing A K] : IsFractionRing (localAt A O) K :=
  .isFractionRing_of_isDomain_of_isLocalization ((MonoidHom.mker O.valuation).comap A.val) _ _

theorem localAt_localAt {O' : ValuationSubring K} (hO' : (localAt A O : Set K) ⊆ O') :
    localAt (localAt A O) O' = localAt A O' := by
  refine le_antisymm (localAt_le_localAt ?_) (localAt_mono (le_localAt A O) O')
  exact localAt_subset (le_localAt A O') fun s hs unit ↦ inv_mem_localAt hs
    ((isUnitIn_localAt_of_valuation_eq_one (le_localAt A O hs) unit).valuation_eq_one hO')

theorem localAt_subset_iff_forall_valuation_lt_one (hA : (A : Set K) ⊆ O) {O' : ValuationSubring K}
    (hA' : (A : Set K) ⊆ O') : (localAt A O : Set K) ⊆ O' ↔
      ∀ a ∈ A, O'.valuation a < 1 → O.valuation a < 1 := by
  refine ⟨fun hO' a ha small ↦ ?_, fun centre_le ↦ localAt_subset hA' fun s hs unit ↦ ?_⟩
  · exact ((dominates_localAt hA).valuation_lt_one_iff_not_isUnitIn (le_localAt A O ha)).2
      fun unit ↦ small.ne (unit.valuation_eq_one hO')
  · have large : 1 ≤ O'.valuation s := not_lt.1 fun small ↦ (centre_le s hs small).ne unit
    exact O'.mem_of_valuation_le_one _ (by simpa using inv_le_one_of_one_le₀ large)

theorem localAt_top_eq_top_iff : localAt A ⊤ = ⊤ ↔ IsFractionRing A K := by
  simp only [Algebra.eq_top_iff, mem_localAt, ValuationSubring.valuation_top_eq_one_iff]
  refine ⟨fun h ↦ IsFractionRing.of_field A K fun z ↦ ?_, fun _ z ↦ ?_⟩
  · obtain ⟨s, hs, hs₀, hsz⟩ := h z
    exact ⟨⟨s * z, hsz⟩, ⟨s, hs⟩, by simp [hs₀]⟩
  · obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective A z
    have hs₀ : (s : K) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hs
    exact ⟨s, s.2, hs₀, by simp [mul_div_cancel₀ _ hs₀]⟩

def centre (A : Subalgebra k K) (O : ValuationSubring K) (hA : (A : Set K) ⊆ O) : Ideal A :=
  (IsLocalRing.maximalIdeal O).comap (A.val.toRingHom.codRestrict O fun a => hA a.2)

instance (hA : (A : Set K) ⊆ O) : (centre A O hA).IsPrime := Ideal.comap_isPrime _ _

theorem mem_centre (hA : (A : Set K) ⊆ O) {a : A} :
    a ∈ centre A O hA ↔ O.valuation (a : K) < 1 :=
  O.valuation_lt_one_iff ⟨a, hA a.2⟩

theorem notMem_centre (hA : (A : Set K) ⊆ O) {a : A} :
    a ∉ centre A O hA ↔ O.valuation (a : K) = 1 := by
  rw [mem_centre, not_lt, ((O.valuation_le_one_iff a).mpr (hA a.2)).ge_iff_eq]

theorem localAt_subset_iff_centre_le (hA : (A : Set K) ⊆ O) {O' : ValuationSubring K}
    (hA' : (A : Set K) ⊆ O') : (localAt A O : Set K) ⊆ O' ↔ centre A O' hA' ≤ centre A O hA := by
  simp only [localAt_subset_iff_forall_valuation_lt_one hA hA', SetLike.le_def, mem_centre,
    Subtype.forall]

theorem exists_eq_centre (p : Ideal A) [p.IsPrime] :
    ∃ (O : ValuationSubring K) (hA : (A : Set K) ⊆ O), p = centre A O hA := by
  obtain ⟨O, chevalley : ∀ a : A, a.1 ∈ O ∧ (O.valuation a < 1 ↔ a ∈ p)⟩ :=
    p.exists_valuationSubring_lt_one_iff A.val.toRingHom
      fun a zero ↦ by simp [show a = 0 from Subtype.ext zero]
  exact ⟨O, fun a ha ↦ (chevalley ⟨a, ha⟩).1,
    Ideal.ext fun a ↦ ((mem_centre _).trans (chevalley a).2).symm⟩

theorem mem_of_forall_mem_localAt {a : K}
    (h : ∀ O : ValuationSubring K, (A : Set K) ⊆ O → a ∈ localAt A O) : a ∈ A := by
  let I : Ideal A := (1 : Submodule A K).colon {a}
  have mem_I (s : A) : s ∈ I ↔ (s : K) * a ∈ A := by
    simp [I, Submodule.mem_colon_singleton, Submodule.mem_one, Subalgebra.smul_def]
  by_contra pole
  obtain ⟨p, _, le⟩ := I.exists_le_maximal (by simpa [Ideal.eq_top_iff_one, mem_I])
  obtain ⟨O, hA, rfl⟩ := exists_eq_centre p
  obtain ⟨s, hs, unit, cleared⟩ := h O hA
  have denominator : ⟨s, hs⟩ ∈ I := (mem_I _).2 cleared
  exact (notMem_centre hA).2 unit (le denominator)

instance [IsIntegrallyClosedIn A K] : IsIntegrallyClosedIn (localAt A O) K := by
  refine Subring.isIntegrallyClosedIn_iff.2 fun a ha ↦ ?_
  obtain ⟨⟨s, unit⟩, integral : IsIntegral A (s * a)⟩ :=
    ha.exists_multiple_integral_of_isLocalization ((MonoidHom.mker O.valuation).comap A.val)
  exact ⟨s, s.2, unit, normalization_le le_rfl integral⟩

theorem Dominates.mem_of_isAlgebraic [IsIntegrallyClosedIn R K] (h : Dominates O R) {G : Type*}
    [CommRing G] [IsDomain G] [IsBezout G] [Algebra G K] [FaithfulSMul G K]
    (mem : ∀ g, algebraMap G K g ∈ R) {a : K} (ha : a ∈ O) (algebraic : IsAlgebraic G a) :
    a ∈ R := by
  have closure {a} (integral : IsIntegral G a) : a ∈ R :=
    normalization_le le_rfl
      (integral.map_of_comp_eq ((algebraMap G K).codRestrict R mem) (.id K) rfl)
  obtain ⟨b, unit, hb, hab⟩ := algebraic.exists_isIntegral_mul (fun g ↦ h.subset (mem g)) ha
  exact h.localAt_eq.le ⟨b, closure hb, unit, mul_comm a b ▸ closure hab⟩

theorem Dominates.coe_eq_of_trdeg_le_one {F : Type*} [Field F] [Algebra F K] {B : Subalgebra F K}
    [IsFractionRing B K] [IsIntegrallyClosedIn B K] (h : Dominates O B)
    (dim : Algebra.trdeg F K ≤ 1) : (B : Set K) = O := by
  refine h.subset.antisymm fun a ha ↦ ?_
  obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective B a
  by_cases algebraic : IsAlgebraic F (c : K)
  · simpa [div_eq_mul_inv] using mul_mem b.2 (B.inv_mem_of_algebraic algebraic)
  let G := Algebra.adjoin F {(c : K)}
  have free : AlgebraicIndependent F fun _ : Unit ↦ (c : K) :=
    algebraicIndependent_unique_type_iff.2 algebraic
  have : Algebra.IsAlgebraic G K :=
    (free.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa)).isAlgebraic_iff.2 fun _ ↦
      isAlgebraic_algebraMap (⟨c, Algebra.self_mem_adjoin_singleton F _⟩ : G)
  exact h.mem_of_isAlgebraic (fun g : G ↦ Algebra.adjoin_singleton_le c.2 g.2) ha
    (Algebra.IsAlgebraic.isAlgebraic _)

section Comap

variable {F : Type*} [Field F] [Algebra F K]

theorem valuation_comap_eq_one_iff (O : ValuationSubring K) {a : F} :
    (O.comap (algebraMap F K)).valuation a = 1 ↔ O.valuation (algebraMap F K a) = 1 :=
  (O.isEquiv_valuation_comap (algebraMap F K)).eq_one_iff_eq_one

theorem Dominates.comap_eq (h : Dominates O R) {O' : ValuationSubring K} (h' : Dominates O' R)
    (constants : ∀ c : F, algebraMap F K c ∈ O → algebraMap F K c ∈ R) :
    O'.comap (algebraMap F K) = O.comap (algebraMap F K) := by
  refine le_antisymm (fun c hc ↦ ?_) fun c hc ↦ h'.subset (constants c hc)
  obtain mem | inv := (O.comap (algebraMap F K)).mem_or_inv_mem c
  · exact mem
  · exact h.subset (h'.mem_of_inv_mem hc (by simpa using constants _ inv))

end Comap

end Ring

end FunctionField
