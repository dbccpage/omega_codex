import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.PatchingSystem
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Prime
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.IsDomain
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Modules.InvertibleOfRankOne
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.KrullFreeOfMaximalDepth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.KrullDepthEqDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.RegularElementQuotient
section
namespace FermatProofs.S_IsRegularLocalRing_quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem

open IsLocalRing RingTheory
open scoped Pointwise

namespace RegularLocalRingBasic

universe u v

theorem maximalIdeal_ne_bot_of_ringKrullDim_pos (R : Type u) [CommRing R] [IsLocalRing R] (hdim : 0 < ringKrullDim R) :
    maximalIdeal R ≠ ⊥ := by
  intro hbot
  rw [ringKrullDim_eq_zero_of_isField
    (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot)] at hdim
  exact hdim.false

namespace No4PatchingCore

section FromABFreeness
variable {R : Type u} [CommRing R]

theorem isLocalRing_quotient_span_singleton [IsLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) : IsLocalRing (R ⧸ Ideal.span {x}) := by
  have hne : Ideal.span {x} ≠ ⊤ := by
    intro h
    exact (maximalIdeal.isMaximal R).ne_top
      (top_le_iff.mp (h ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
  haveI : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem exists_ringKrullDim_eq_natCast (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) := by
  have h1 : ringKrullDim R ≠ ⊤ := ringKrullDim_ne_top
  have h2 : ringKrullDim R ≠ ⊥ := ringKrullDim_ne_bot
  cases hd : ringKrullDim R with
  | bot => exact absurd hd h2
  | coe d =>
    cases d with
    | top => exact absurd hd (by simpa using h1)
    | coe d => exact ⟨d, rfl⟩

end FromABFreeness

section Exchange0
variable (R : Type u) [CommRing R]

theorem exists_finite_span_eq_maximalIdeal_mem [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ S : Set R, x ∈ S ∧ S.Finite ∧ S.ncard ≤ (maximalIdeal R).spanFinrank ∧
      Ideal.span S = maximalIdeal R := by
  classical

  set ξ : CotangentSpace R := (maximalIdeal R).toCotangent ⟨x, hx⟩ with hξdef
  have hξ0 : ξ ≠ 0 := by
    rw [hξdef, ne_eq, Ideal.toCotangent_eq_zero]
    exact hx2

  have hli : LinearIndepOn (ResidueField R) id ({ξ} : Set (CotangentSpace R)) := by
    refine LinearIndepOn.singleton' ?_
    intro r hr
    rcases smul_eq_zero.mp hr with h | h
    · exact h
    · exact absurd h hξ0

  obtain ⟨B, hξB, hBfin, hBcard, hBspan⟩ :
      ∃ B : Set (CotangentSpace R), ξ ∈ B ∧ B.Finite ∧
        B.ncard = (maximalIdeal R).spanFinrank ∧
        Submodule.span (ResidueField R) B = ⊤ := by
    refine ⟨hli.extend (Set.subset_univ _),
      hli.subset_extend _ (Set.mem_singleton ξ), ?_, ?_, ?_⟩
    · haveI : Finite (hli.extend (Set.subset_univ ({ξ} : Set (CotangentSpace R)))) :=
        Module.Finite.finite_basis (Module.Basis.extend hli)
      exact Set.toFinite _
    · haveI : Finite (hli.extend (Set.subset_univ ({ξ} : Set (CotangentSpace R)))) :=
        Module.Finite.finite_basis (Module.Basis.extend hli)
      haveI : Fintype (hli.extend (Set.subset_univ ({ξ} : Set (CotangentSpace R)))) :=
        Fintype.ofFinite _
      rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R,
        Module.finrank_eq_card_basis (Module.Basis.extend hli),
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    · have h1 := (Module.Basis.extend hli).span_eq
      rwa [Module.Basis.range_extend] at h1

  choose lift hlift using (maximalIdeal R).toCotangent_surjective
  set S₀ : Set ↥(maximalIdeal R) := insert ⟨x, hx⟩ (lift '' (B \ {ξ})) with hS₀def

  have himg : (maximalIdeal R).toCotangent '' S₀ = B := by
    rw [hS₀def, Set.image_insert_eq, ← hξdef, ← Set.image_comp]
    have hcomp : ((maximalIdeal R).toCotangent ∘ lift) '' (B \ {ξ}) = B \ {ξ} := by
      have : ∀ v ∈ B \ {ξ}, ((maximalIdeal R).toCotangent ∘ lift) v = id v :=
        fun v _ => hlift v
      rw [Set.image_congr this, Set.image_id]
    rw [hcomp, Set.insert_diff_singleton, Set.insert_eq_self.mpr hξB]

  have hspanR : Submodule.span R S₀ = ⊤ := by
    apply IsLocalRing.CotangentSpace.span_image_eq_top_iff.mp
    rw [himg, hBspan]
  have hspan : Ideal.span ((↑) '' S₀ : Set R) = maximalIdeal R := by
    have hmap := congrArg (Submodule.map (maximalIdeal R).subtype) hspanR
    rwa [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap

  refine ⟨(↑) '' S₀, ⟨⟨x, hx⟩, by rw [hS₀def]; exact Set.mem_insert _ _, rfl⟩, ?_, ?_, hspan⟩
  · rw [hS₀def]
    exact (((hBfin.diff).image _).insert _).image _
  ·
    have hfin₁ : (lift '' (B \ {ξ})).Finite := (hBfin.diff).image _
    have h1 : ((↑) '' S₀ : Set R).ncard ≤ S₀.ncard := by
      apply Set.ncard_image_le
      rw [hS₀def]; exact hfin₁.insert _
    have h2 : S₀.ncard ≤ (lift '' (B \ {ξ})).ncard + 1 := by
      rw [hS₀def]; exact Set.ncard_insert_le _ _
    have h3 : (lift '' (B \ {ξ})).ncard ≤ (B \ {ξ}).ncard :=
      Set.ncard_image_le hBfin.diff
    have h4 : (B \ {ξ}).ncard + 1 = B.ncard :=
      Set.ncard_diff_singleton_add_one hξB hBfin
    omega

end Exchange0

section PrimeAvoidance

theorem maximalIdeal_notMem_minimalPrimes_of_ringKrullDim_pos
    (R : Type u) [CommRing R] [IsLocalRing R] (hdim : 0 < ringKrullDim R) :
    maximalIdeal R ∉ minimalPrimes R := by
  intro hmem

  have hall : ∀ p : PrimeSpectrum R, p.asIdeal = maximalIdeal R := fun p =>
    le_antisymm (IsLocalRing.le_maximalIdeal p.isPrime.ne_top)
      (hmem.2 ⟨p.isPrime, bot_le⟩ (IsLocalRing.le_maximalIdeal p.isPrime.ne_top))
  haveI : Subsingleton (PrimeSpectrum R) :=
    ⟨fun p q => PrimeSpectrum.ext ((hall p).trans (hall q).symm)⟩
  have heq : ringKrullDim R = 0 := by
    rw [ringKrullDim]
    haveI : Nonempty (PrimeSpectrum R) := ⟨⟨maximalIdeal R, inferInstance⟩⟩
    letI : Unique (PrimeSpectrum R) := uniqueOfSubsingleton (Classical.arbitrary _)
    exact Order.krullDim_eq_zero_of_unique
  rw [heq] at hdim
  exact hdim.false

theorem exists_parameter_notMem_minimalPrimes
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hdim : 0 < ringKrullDim R) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  classical
  have hbot : maximalIdeal R ≠ ⊥ :=
    RegularLocalRingBasic.maximalIdeal_ne_bot_of_ringKrullDim_pos R hdim

  have hfin : (insert ((maximalIdeal R) ^ 2) (minimalPrimes R)).Finite :=
    Set.Finite.insert _ (minimalPrimes.finite_of_isNoetherianRing R)

  have hnotle : ¬ ∃ I ∈ hfin.toFinset, maximalIdeal R ≤ I := by
    rintro ⟨I, hIs, hle⟩
    rw [Set.Finite.mem_toFinset, Set.mem_insert_iff] at hIs
    rcases hIs with rfl | hI
    ·
      refine hbot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R)
        (maximalIdeal R) (IsNoetherian.noetherian _) ?_
        (IsLocalRing.maximalIdeal_le_jacobson _))
      rwa [Ideal.smul_eq_mul, ← pow_two]
    ·
      have hp_prime : I.IsPrime := Ideal.minimalPrimes_isPrime hI
      have heq : I = maximalIdeal R :=
        (IsLocalRing.le_maximalIdeal hp_prime.ne_top).antisymm hle
      rw [heq] at hI
      exact maximalIdeal_notMem_minimalPrimes_of_ringKrullDim_pos R hdim hI

  have havoid : ¬ ((maximalIdeal R : Set R) ⊆
      ⋃ I ∈ (hfin.toFinset : Set (Ideal R)), (I : Set R)) := by
    intro hsub
    refine hnotle ((Ideal.subset_union_prime (s := hfin.toFinset) (f := fun I => I)
      ((maximalIdeal R) ^ 2) ((maximalIdeal R) ^ 2) ?_).mp hsub)
    intro I hIs hI₁ _
    rw [Set.Finite.mem_toFinset, Set.mem_insert_iff] at hIs
    rcases hIs with rfl | hI
    · exact absurd rfl hI₁
    · exact Ideal.minimalPrimes_isPrime hI

  rw [hfin.coe_toFinset] at havoid
  obtain ⟨x, hxm, hxout⟩ := Set.not_subset.mp havoid
  refine ⟨x, hxm, ?_, ?_⟩
  ·
    intro hx2
    exact hxout (Set.mem_biUnion (Set.mem_insert _ _) hx2)
  ·
    intro p hp hxp
    exact hxout (Set.mem_biUnion (Set.mem_insert_of_mem _ hp) hxp)

end PrimeAvoidance

section DimensionDrop

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem annihilator_self_eq_bot (R : Type u) [CommRing R] : Module.annihilator R R = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  simpa using Module.mem_annihilator.mp hr 1

theorem ringKrullDim_quotSMulTop_succ_eq_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (QuotSMulTop x R) + 1 = ringKrullDim R := by
  rw [← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_self_eq_ringKrullDim]
  refine Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
    ?_ hx
  intro p hp
  refine hxmin p ?_
  rwa [annihilator_self_eq_bot] at hp

theorem ringKrullDim_quotient_span_singleton_succ_eq_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  have hkey : ringKrullDim (QuotSMulTop x R) + 1 = ringKrullDim R :=
    ringKrullDim_quotSMulTop_succ_eq_of_forall_notMem_minimalPrimes hx hxmin
  have hspan : Ideal.span {x} = x • (⊤ : Ideal R) := by
    simp [← Submodule.ideal_span_singleton_smul]
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq R hspan).toRingEquiv]
  exact hkey

end DimensionDrop

section QuotientRegularity

variable (R : Type u) [CommRing R] [IsRegularLocalRing R]

theorem isRegularLocalRing_quotient_span_singleton_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) [IsLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 =
        (maximalIdeal R).spanFinrank := by

  obtain ⟨S, hxS, hSfin, hScard, hSspan⟩ :=
    exists_finite_span_eq_maximalIdeal_mem R hx hx2

  have hmax' : (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x})) =
      maximalIdeal (R ⧸ Ideal.span {x}) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmkx : (Ideal.Quotient.mk (Ideal.span {x})) x = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hmap : (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x})) =
      Ideal.span ((Ideal.Quotient.mk (Ideal.span {x})) '' (S \ {x})) := by
    rw [← hSspan, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      by_cases hyx : y = x
      · subst hyx
        rw [SetLike.mem_coe, hmkx]
        exact Submodule.zero_mem _
      · exact Ideal.subset_span ⟨y, ⟨hy, hyx⟩, rfl⟩
    · exact Ideal.span_mono (Set.image_mono Set.diff_subset)

  have hsf_le : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 ≤
      (maximalIdeal R).spanFinrank := by
    have h1 : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ (S \ {x}).ncard := by
      rw [← hmax', hmap]
      exact le_trans
        (Submodule.spanFinrank_span_le_ncard_of_finite ((hSfin.diff).image _))
        (Set.ncard_image_le hSfin.diff)
    have h2 : (S \ {x}).ncard + 1 = S.ncard :=
      Set.ncard_diff_singleton_add_one hxS hSfin
    omega

  have hkrull : ringKrullDim (R ⧸ Ideal.span {x}) ≤
      ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) :=
    ringKrullDim_le_spanFinrank_maximalIdeal _
  have hdrop : ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
    ringKrullDim_quotient_span_singleton_succ_eq_of_forall_notMem_minimalPrimes hx hxmin
  have hregR : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)

  have hsqueeze : (maximalIdeal R).spanFinrank ≤
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
    have hcalc : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤
        (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
      rw [hregR, ← hdrop]
      calc ringKrullDim (R ⧸ Ideal.span {x}) + 1
          ≤ ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) + 1 :=
            add_le_add hkrull le_rfl
        _ = (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
            push_cast
            ring
    exact_mod_cast hcalc
  have hkey : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 =
      (maximalIdeal R).spanFinrank := by omega

  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast (R ⧸ Ideal.span {x})
  have hd1 : (d : ℕ) + 1 = (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
    have hcast : ((d + 1 : ℕ) : WithBot ℕ∞) =
        (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
      have h5 : ringKrullDim (R ⧸ Ideal.span {x}) + 1 =
          (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
        rw [hdrop, ← hregR]
        exact_mod_cast congrArg (Nat.cast : ℕ → WithBot ℕ∞) hkey.symm
      rw [hd] at h5
      rw [← h5]
      push_cast
      ring
    exact_mod_cast hcast
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, hkey⟩
  rw [hd]
  have : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by omega
  exact_mod_cast this.le

end QuotientRegularity

section MatsumuraDomain

theorem isDomain_of_isRegularLocalRing_aux :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = n → IsDomain R := by
  intro n
  induction n with
  | zero =>

    intro R _ _ hn
    have hbot : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot
        ((maximalIdeal R).fg_of_isNoetherianRing)).mp hn
    haveI hprime : (⊥ : Ideal R).IsPrime := hbot ▸ (maximalIdeal.isMaximal R).isPrime
    exact IsDomain.of_bot_isPrime R
  | succ n IH =>
    intro R _ _ hn

    have hdim : ringKrullDim R = ((n + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hn]
    have hdim_pos : 0 < ringKrullDim R := by
      rw [hdim]
      exact_mod_cast Nat.succ_pos n

    obtain ⟨x, hx_mem, hx_sq, hx_min⟩ := exists_parameter_notMem_minimalPrimes R hdim_pos

    haveI hloc : IsLocalRing (R ⧸ Ideal.span {x}) :=
      isLocalRing_quotient_span_singleton hx_mem
    obtain ⟨hreg', hsf'⟩ :=
      isRegularLocalRing_quotient_span_singleton_of_forall_notMem_minimalPrimes R
        hx_mem hx_sq hx_min
    haveI := hreg'
    have hsf'n : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = n := by
      rw [hn] at hsf'
      omega

    have hdom' : IsDomain (R ⧸ Ideal.span {x}) := IH (R ⧸ Ideal.span {x}) hsf'n
    have hprime : (Ideal.span {x}).IsPrime := by
      rw [← Ideal.Quotient.isDomain_iff_prime]
      exact hdom'

    haveI := hprime
    obtain ⟨p, hp_min, hp_le⟩ :=
      Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := Ideal.span {x}) bot_le
    have hp_prime : p.IsPrime := Ideal.minimalPrimes_isPrime hp_min
    have hxp : x ∉ p := hx_min p hp_min

    have hple : p ≤ (maximalIdeal R) • p := by
      intro a ha
      obtain ⟨r, hrx⟩ := Ideal.mem_span_singleton'.mp (hp_le ha)
      have hrp : r ∈ p := by
        have hmem : r * x ∈ p := by rw [hrx]; exact ha
        rcases hp_prime.mem_or_mem hmem with h | h
        · exact h
        · exact absurd h hxp
      rw [Ideal.smul_eq_mul, ← hrx, mul_comm r x]
      exact Ideal.mul_mem_mul hx_mem hrp

    have hp_bot : p = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
        (IsNoetherian.noetherian p) hple (IsLocalRing.maximalIdeal_le_jacobson _)

    haveI : (⊥ : Ideal R).IsPrime := hp_bot ▸ hp_prime
    exact IsDomain.of_bot_isPrime R

theorem isDomain_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_isRegularLocalRing_aux ((maximalIdeal R).spanFinrank) R rfl

end MatsumuraDomain

end No4PatchingCore

end RegularLocalRingBasic

open IsLocalRing

theorem solution
    (R : Type*) [CommRing R] [IsRegularLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) [IsLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank :=
  RegularLocalRingBasic.No4PatchingCore.isRegularLocalRing_quotient_span_singleton_of_forall_notMem_minimalPrimes R hx hx2 hxmin
end S_IsRegularLocalRing_quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem
end FermatProofs
end
section

open IsLocalRing
theorem IsRegularLocalRing.quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem
    (R : Type*) [CommRing R] [IsRegularLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) [IsLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank := by p2m_exact_reverting @_root_.FermatProofs.S_IsRegularLocalRing_quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem.solution
end
section
namespace FermatProofs.S_UniqueFactorizationMonoid_of_isLocalization_away_of_prime

set_option autoImplicit false

namespace NagataCriterion

open IsLocalization

variable {R : Type*} [CommRing R] [IsDomain R]

lemma pow_dvd_of_pow_dvd_mul_left {x r : R} (hx : Prime x) (hr : ¬x ∣ r) :
    ∀ (n : ℕ) (c : R), x ^ n ∣ r * c → x ^ n ∣ c := by
  intro n
  induction n with
  | zero => intro c _; simp
  | succ n ih =>
    intro c h
    have hxc : x ∣ c := by
      have : x ∣ r * c := (dvd_pow_self x n.succ_ne_zero).trans h
      exact (hx.dvd_or_dvd this).resolve_left hr
    obtain ⟨c', rfl⟩ := hxc
    rw [pow_succ, mul_left_comm] at h
    have h' : x ^ n ∣ r * c' := by
      obtain ⟨d, hd⟩ := h
      refine ⟨d, mul_left_cancel₀ hx.ne_zero ?_⟩
      rw [hd]; ring
    rw [pow_succ, mul_comm]
    exact mul_dvd_mul_left x (ih c' h')

variable {x : R} (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away x S]

lemma algebraMap_injective (hx0 : x ≠ 0) : Function.Injective (algebraMap R S) :=
  IsLocalization.injective S (M := Submonoid.powers x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)

lemma prime_of_prime_algebraMap (hx : Prime x) {r₀ : R} (hr₀ : ¬x ∣ r₀) (hunit : ¬IsUnit r₀)
    (hprime : Prime (algebraMap R S r₀)) : Prime r₀ := by
  have hinj := algebraMap_injective S hx.ne_zero
  refine ⟨fun h => hprime.ne_zero (by rw [h, map_zero]), hunit, fun a b hab => ?_⟩

  have key : ∀ a : R, algebraMap R S r₀ ∣ algebraMap R S a → r₀ ∣ a := by
    intro a ⟨d, hd⟩
    obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers x) d
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (s : R) x).mp s.2

    have h1 : algebraMap R S (a * x ^ n) = algebraMap R S (r₀ * c) := by
      rw [map_mul, map_mul, hd, hn, mul_assoc, IsLocalization.mk'_spec]
    have h2 : a * x ^ n = r₀ * c := hinj h1
    have h3 : x ^ n ∣ r₀ * c := ⟨a, by rw [← h2, mul_comm]⟩
    obtain ⟨c', rfl⟩ := pow_dvd_of_pow_dvd_mul_left hx hr₀ n c h3
    refine ⟨c', mul_right_cancel₀ (pow_ne_zero n hx.ne_zero) ?_⟩
    rw [h2]; ring
  have : algebraMap R S r₀ ∣ algebraMap R S a * algebraMap R S b := by
    rw [← map_mul]; exact map_dvd (algebraMap R S) hab
  rcases hprime.dvd_or_dvd this with h | h
  · exact Or.inl (key a h)
  · exact Or.inr (key b h)

theorem main [IsNoetherianRing R] (hx : Prime x) [IsDomain S] [UniqueFactorizationMonoid S] :
    UniqueFactorizationMonoid R := by
  classical
  have hinj := algebraMap_injective S hx.ne_zero
  refine UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr fun P hP0 hP => ?_
  by_cases hxP : x ∈ P
  · exact ⟨x, hxP, hx⟩

  have hdisj : Disjoint (Submonoid.powers x : Set R) (P : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hxP (hP.mem_of_pow_mem n hn)
  have hPS : (P.map (algebraMap R S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x) S P hP hdisj
  have hPS0 : P.map (algebraMap R S) ≠ ⊥ := by
    intro h
    apply hP0
    rw [eq_bot_iff]
    intro r hr
    have : algebraMap R S r ∈ P.map (algebraMap R S) := Ideal.mem_map_of_mem _ hr
    rw [h, Ideal.mem_bot] at this
    exact (Ideal.mem_bot).mpr (hinj (by rw [this, map_zero]))
  obtain ⟨π, hπP, hπ⟩ :=
    (UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mp ‹_›) _ hPS0 hPS

  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers x) π
  have hunit_s : IsUnit (algebraMap R S s) := IsLocalization.map_units S s
  have hr_assoc : Associated (IsLocalization.mk' S r s) (algebraMap R S r) := by
    refine ⟨hunit_s.unit, ?_⟩
    rw [IsUnit.unit_spec, IsLocalization.mk'_spec]
  have hrS : Prime (algebraMap R S r) := hr_assoc.prime hπ
  have hrP : r ∈ P := by
    have hmem : algebraMap R S r ∈ P.map (algebraMap R S) := by
      have := Ideal.mul_mem_right (algebraMap R S s) _ hπP
      rwa [IsLocalization.mk'_spec] at this
    have : r ∈ (P.map (algebraMap R S)).under R := Ideal.mem_comap.mpr hmem
    rwa [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) S hP hdisj] at this
  have hr0 : r ≠ 0 := fun h => hrS.ne_zero (by rw [h, map_zero])

  obtain ⟨e, r₀, hxr₀, rfl⟩ := WfDvdMonoid.max_power_factor' hr0 hx.not_unit
  have hr₀P : r₀ ∈ P :=
    (hP.mem_or_mem hrP).resolve_left fun h => hxP (hP.mem_of_pow_mem e h)
  have hr₀S : Prime (algebraMap R S r₀) := by
    have hassoc : Associated (algebraMap R S (x ^ e * r₀)) (algebraMap R S r₀) := by
      refine ⟨((IsLocalization.map_units S
        (⟨x ^ e, (Submonoid.mem_powers_iff _ _).mpr ⟨e, rfl⟩⟩ : Submonoid.powers x)).unit)⁻¹, ?_⟩
      rw [map_mul, mul_comm (algebraMap R S (x ^ e)), mul_assoc, IsUnit.mul_val_inv, mul_one]
    exact hassoc.prime hrS
  have hr₀unit : ¬IsUnit r₀ := fun h => hP.ne_top (P.eq_top_of_isUnit_mem hr₀P h)
  exact ⟨r₀, hr₀P, prime_of_prime_algebraMap S hx hxr₀ hr₀unit hr₀S⟩

end NagataCriterion

theorem solution
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {x : R} (hx : Prime x)
    (S : Type*) [CommRing S] [IsDomain S] [Algebra R S] [IsLocalization.Away x S]
    [UniqueFactorizationMonoid S] : UniqueFactorizationMonoid R :=
  NagataCriterion.main S hx
end S_UniqueFactorizationMonoid_of_isLocalization_away_of_prime
end FermatProofs
end
section

set_option autoImplicit false

theorem UniqueFactorizationMonoid.of_isLocalization_away_of_prime
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {x : R} (hx : Prime x)
    (S : Type*) [CommRing S] [IsDomain S] [Algebra R S] [IsLocalization.Away x S]
    [UniqueFactorizationMonoid S] : UniqueFactorizationMonoid R := by p2m_exact_reverting @_root_.FermatProofs.S_UniqueFactorizationMonoid_of_isLocalization_away_of_prime.solution
end
section
namespace FermatProofs.S_isSMulRegular_iff_of_free

theorem solution {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Nontrivial M] {r : R} :
    IsSMulRegular M r ↔ IsSMulRegular R r := by
  let I := Module.Free.ChooseBasisIndex R M
  let b : Module.Basis I R M := Module.Free.chooseBasis R M
  constructor
  · intro H m n h
    have i : I := Nonempty.some inferInstance
    have := @H (m • b i) (n • b i) (by simp_all [← mul_smul])
    simpa using congr(b.repr $this i)
  · intro H m n h
    apply b.repr.injective
    ext i
    replace h := congr(b.repr $h i)
    simp only [map_smul] at h
    exact H h
end S_isSMulRegular_iff_of_free
end FermatProofs
end
section

theorem isSMulRegular_iff_of_free {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Nontrivial M] {r : R} :
    IsSMulRegular M r ↔ IsSMulRegular R r := by p2m_exact_reverting @_root_.FermatProofs.S_isSMulRegular_iff_of_free.solution
end
section
namespace FermatProofs.S_RingTheory_Sequence_isWeaklyRegular_of_free_aux

open scoped Pointwise TensorProduct

theorem solution.{u, v} {R : Type u} {M : Type max u v} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Nontrivial M] {s : List R} :
    RingTheory.Sequence.IsWeaklyRegular M s ↔ RingTheory.Sequence.IsWeaklyRegular R s := by
  generalize hn : s.length = n
  induction n generalizing R M with
  | zero => simp_all
  | succ n IH =>
    cases s with
    | nil => simp at hn
    | cons x xs =>
    let e : QuotSMulTop x R ≃ₗ[R] R ⧸ Ideal.span {x} := Submodule.quotEquivOfEq _ _
      (by rw [← Submodule.ideal_span_singleton_smul]; simp)
    let e' := QuotSMulTop.equivQuotTensor x M
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff,
      e.isWeaklyRegular_congr, e'.isWeaklyRegular_congr,
      ← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R ⧸ Ideal.span {x}),
      ← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R := R) (R ⧸ Ideal.span {x})]
    refine and_congr isSMulRegular_iff_of_free ?_
    cases subsingleton_or_nontrivial (R ⧸ Ideal.span {x})
    · haveI : Subsingleton ((R ⧸ Ideal.span {x}) ⊗[R] M) := Module.subsingleton (R ⧸ Ideal.span {x}) _
      exact iff_of_true
        ((RingTheory.Sequence.isWeaklyRegular_iff_Fin ..).mpr fun _ _ _ _ ↦ Subsingleton.elim _ _)
        ((RingTheory.Sequence.isWeaklyRegular_iff_Fin ..).mpr fun _ _ _ _ ↦ Subsingleton.elim _ _)
    exact IH (by simp_all)
end S_RingTheory_Sequence_isWeaklyRegular_of_free_aux
end FermatProofs
end
section

universe u v

open scoped Pointwise TensorProduct
theorem RingTheory.Sequence.isWeaklyRegular_of_free_aux {R : Type u} {M : Type max u v} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Nontrivial M] {s : List R} :
    RingTheory.Sequence.IsWeaklyRegular M s ↔ RingTheory.Sequence.IsWeaklyRegular R s := by p2m_exact_reverting @_root_.FermatProofs.S_RingTheory_Sequence_isWeaklyRegular_of_free_aux.solution
end
section
namespace FermatProofs.S_RingTheory_Sequence_isWeaklyRegular_of_free

open scoped Pointwise TensorProduct

theorem solution {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Nontrivial M] {s : List R} :
    RingTheory.Sequence.IsWeaklyRegular M s ↔ RingTheory.Sequence.IsWeaklyRegular R s := by
  let b := Module.Free.chooseBasis R M
  have : Nontrivial R := Module.nontrivial R M
  rw [b.repr.isWeaklyRegular_congr, RingTheory.Sequence.isWeaklyRegular_of_free_aux]
end S_RingTheory_Sequence_isWeaklyRegular_of_free
end FermatProofs
end
section

open scoped Pointwise TensorProduct
theorem RingTheory.Sequence.isWeaklyRegular_of_free {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Nontrivial M] {s : List R} :
    RingTheory.Sequence.IsWeaklyRegular M s ↔ RingTheory.Sequence.IsWeaklyRegular R s := by p2m_exact_reverting @_root_.FermatProofs.S_RingTheory_Sequence_isWeaklyRegular_of_free.solution
end
section
namespace FermatProofs.S_Module_depth_le_ringKrullDim

set_option autoImplicit false

open IsLocalRing RingTheory

namespace Module
p2m_export "Module" "support mem_annihilator annihilator mk annihilator_eq_top_iff support_eq_empty_iff support_eq_zeroLocus length depth"
p2m_open "Module"

variable (R M : Type*) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

private lemma depth_le_krullDim_support' [Nontrivial M] [Module.Finite R M] :
    .some (Module.depth R M) ≤ Order.krullDim (Module.support R M) := by
  have : Nonempty (Module.support R M) := by
    rwa [Set.nonempty_coe_sort, Set.nonempty_iff_ne_empty,
      ne_eq, support_eq_empty_iff, not_subsingleton_iff_nontrivial]
  cases h : Order.krullDim (Module.support R M) with
  | bot => simpa using Order.krullDim_nonneg.trans_eq h
  | coe n =>
  cases n with
  | top => simp
  | coe n =>
  clear this
  simp only [WithBot.coe_le_coe, ge_iff_le]
  induction n using Nat.strong_induction_on generalizing M with
  | h n IH =>
    rw [depth, sSup_le_iff]
    rintro _ ⟨l, hl, hl', rfl⟩
    apply WithTop.coe_le_coe.mpr ?_
    cases l with
    | nil => simp
    | cons x l =>
    simp only [Sequence.isWeaklyRegular_cons_iff] at hl
    have : Nontrivial (QuotSMulTop x M) := by
      apply Submodule.Quotient.nontrivial_iff.2
      rw [← Submodule.ideal_span_singleton_smul, ne_comm]
      apply Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      refine le_trans ?_ (maximalIdeal_le_jacobson _)
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hl' _ (by simp)
    rw [Module.support_eq_zeroLocus, ← ringKrullDim_quotient] at h
    let f : (R ⧸ annihilator R M) ⧸ Ideal.span {(Ideal.Quotient.mk (annihilator R M)) x} →+*
        R ⧸ annihilator R (QuotSMulTop x M) :=
      Ideal.Quotient.lift _ (Ideal.quotientMap _ (.id R)
        (LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _)))
        (show Ideal.span _ ≤ RingHom.ker _ by
          rw [Ideal.span_le, Set.singleton_subset_iff]
          simp only [SetLike.mem_coe, RingHom.mem_ker, Ideal.quotientMap_mk, RingHom.id_apply,
            Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
          intro m
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          exact ⟨m, trivial, rfl⟩)
    have hf : Function.Surjective f := by
      apply Ideal.Quotient.lift_surjective_of_surjective
      apply Ideal.Quotient.lift_surjective_of_surjective
      exact Ideal.Quotient.mk_surjective
    have := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (R := R ⧸ annihilator R M)
        (r := Ideal.Quotient.mk _ x) (by
      rw [← nonZeroDivisorsLeft_eq_nonZeroDivisors]
      intro z hz
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [← map_mul, Ideal.Quotient.eq_zero_iff_mem,
        Module.mem_annihilator] at hz ⊢
      intro m
      apply hl.1
      simpa [smul_comm x, mul_smul] using hz m)
    rw [h] at this
    replace this := (add_le_add (ringKrullDim_le_of_surjective f hf) le_rfl).trans this
    cases h2 : ringKrullDim (R ⧸ annihilator R (QuotSMulTop x M)) with
    | bot =>
      have : Nontrivial (R ⧸ annihilator R (QuotSMulTop x M)) := by
        rw [Ideal.Quotient.nontrivial_iff, ← Submodule.annihilator_top, ne_eq,
          Submodule.annihilator_eq_top_iff]
        exact top_ne_bot
      have := ringKrullDim_nonneg_of_nontrivial.trans_eq h2
      simp at this
    | coe m =>
    cases m with
    | top =>
      have : (⊤ : ℕ∞) ≤ (n : ℕ) := by apply WithBot.coe_le_coe.mp; (simp only [h2] at this; exact this)
      cases (ENat.coe_lt_top n).not_ge this
    | coe m =>
    rw [h2] at this
    replace this : m + 1 ≤ n := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp this)
    replace IH := IH m (Nat.lt_of_succ_le this) (QuotSMulTop x M)
      (by rwa [Module.support_eq_zeroLocus, ← ringKrullDim_quotient])
    have hlen : (l.length : ℕ∞) ≤ (m : ℕ∞) := by
      have hld : l.length ≤ Module.depth R (QuotSMulTop x M) :=
        le_sSup ⟨l, hl.2, fun r hr => hl' r (List.mem_cons_of_mem _ hr), rfl⟩
      exact hld.trans IH
    replace hlen := WithTop.coe_le_coe.mp hlen
    simp only [List.length_cons, ge_iff_le]
    omega

private lemma depth_le_dim_annihilator' [Nontrivial M] [Module.Finite R M] :
    .some (Module.depth R M) ≤ ringKrullDim (R ⧸ Module.annihilator R M) := by
  rw [ringKrullDim_quotient, ← Module.support_eq_zeroLocus]
  exact depth_le_krullDim_support' R M

end Module

theorem solution {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Nontrivial M] [Module.Finite R M] :
    .some (Module.depth R M) ≤ ringKrullDim R :=
  (Module.depth_le_dim_annihilator' R M).trans (ringKrullDim_quotient_le _)
end S_Module_depth_le_ringKrullDim
end FermatProofs
end
section

theorem Module.depth_le_ringKrullDim {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Nontrivial M] [Module.Finite R M] :
    .some (Module.depth R M) ≤ ringKrullDim R := by p2m_exact_reverting @_root_.FermatProofs.S_Module_depth_le_ringKrullDim.solution
end
section
namespace FermatProofs.S_Module_exists_mem_maximalIdeal_isSMulRegular_isSMulRegular

theorem solution {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (N₁ N₂ : Type*) [AddCommGroup N₁] [Module R N₁] [Module.Finite R N₁] [AddCommGroup N₂] [Module R N₂] [Module.Finite R N₂] (h₁ : ¬ IsAssociatedPrime (IsLocalRing.maximalIdeal R) N₁) (h₂ : ¬ IsAssociatedPrime (IsLocalRing.maximalIdeal R) N₂) :
    ∃ z ∈ IsLocalRing.maximalIdeal R, IsSMulRegular N₁ z ∧ IsSMulRegular N₂ z := by
  by_contra hcon
  have hsub : (IsLocalRing.maximalIdeal R : Set R) ⊆
      ⋃ p ∈ (associatedPrimes R N₁ ∪ associatedPrimes R N₂ : Set (Ideal R)), (p : Set R) := by
    intro z hz
    rw [Set.biUnion_union]
    by_cases hreg : IsSMulRegular N₁ z
    · refine Set.mem_union_right _ ?_
      rw [biUnion_associatedPrimes_eq_compl_regular R N₂]
      exact fun hreg2 => hcon ⟨z, hz, hreg, hreg2⟩
    · refine Set.mem_union_left _ ?_
      rw [biUnion_associatedPrimes_eq_compl_regular R N₁]
      exact hreg
  have hfin : (associatedPrimes R N₁ ∪ associatedPrimes R N₂).Finite :=
    (associatedPrimes.finite R N₁).union (associatedPrimes.finite R N₂)
  have hprime : ∀ p ∈ (associatedPrimes R N₁ ∪ associatedPrimes R N₂),
      p ≠ (⊥ : Ideal R) → p ≠ (⊥ : Ideal R) → (id p).IsPrime := by
    rintro p (hp | hp) - -
    · exact hp.isPrime
    · exact hp.isPrime
  obtain ⟨p, hpmem, hple⟩ := (Ideal.subset_union_prime_finite hfin (f := id)
    (I := IsLocalRing.maximalIdeal R) ⊥ ⊥ hprime).mp (by simpa using hsub)
  have hpprime : p.IsPrime := by
    rcases hpmem with hp | hp
    · exact hp.isPrime
    · exact hp.isPrime
  have hpeq : p = IsLocalRing.maximalIdeal R := le_antisymm (IsLocalRing.le_maximalIdeal hpprime.ne_top) hple
  rw [hpeq] at hpmem
  rcases hpmem with hp | hp
  · exact h₁ hp
  · exact h₂ hp
end S_Module_exists_mem_maximalIdeal_isSMulRegular_isSMulRegular
end FermatProofs
end
section

theorem Module.exists_mem_maximalIdeal_isSMulRegular_isSMulRegular {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (N₁ N₂ : Type*) [AddCommGroup N₁] [Module R N₁] [Module.Finite R N₁] [AddCommGroup N₂] [Module R N₂] [Module.Finite R N₂] (h₁ : ¬ IsAssociatedPrime (IsLocalRing.maximalIdeal R) N₁) (h₂ : ¬ IsAssociatedPrime (IsLocalRing.maximalIdeal R) N₂) :
    ∃ z ∈ IsLocalRing.maximalIdeal R, IsSMulRegular N₁ z ∧ IsSMulRegular N₂ z := by p2m_exact_reverting @_root_.FermatProofs.S_Module_exists_mem_maximalIdeal_isSMulRegular_isSMulRegular.solution
end
section
namespace FermatProofs.S_IsRegularRing_uniqueFactorizationMonoid_of_isLocalRing

set_option autoImplicit false

open IsLocalRing RingTheory.Sequence
open scoped TensorProduct

universe u v w

namespace AuslanderBuchsbaumUFD
namespace DepthLemma

variable {R : Type*} [CommRing R] [IsLocalRing R]

lemma length_le_depth {M : Type*} [AddCommGroup M] [Module R M] {rs : List R}
    (h1 : IsWeaklyRegular M rs) (h2 : ∀ r ∈ rs, r ∈ maximalIdeal R) :
    (rs.length : ℕ∞) ≤ Module.depth R M :=
  le_sSup ⟨rs, h1, h2, rfl⟩

lemma exists_isSMulRegular_of_one_le_depth {M : Type*} [AddCommGroup M] [Module R M]
    (h : 1 ≤ Module.depth R M) : ∃ x ∈ maximalIdeal R, IsSMulRegular M x := by
  by_contra hcon
  push Not at hcon
  have : Module.depth R M ≤ 0 := by
    apply sSup_le
    rintro _ ⟨rs, h1, h2, rfl⟩
    cases rs with
    | nil => simp
    | cons r rs =>
      exact absurd ((isWeaklyRegular_cons_iff M r rs).mp h1).1 (hcon r (h2 r (by simp)))
  exact absurd (h.trans this) (by simp)

lemma not_isAssociatedPrime_of_isSMulRegular [IsNoetherianRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    {x : R} (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular M x) :
    ¬ IsAssociatedPrime (maximalIdeal R) M := by
  intro h
  obtain ⟨m, hm⟩ := (isAssociatedPrime_iff.mp h).2
  have hxm : x • m = 0 := by
    have : x ∈ Submodule.colon ⊥ {m} := hm ▸ hx
    simpa [Submodule.mem_colon_singleton] using this
  have hm0 : m = 0 := hreg (by simpa using hxm)
  apply (maximalIdeal.isMaximal R).ne_top
  rw [hm, hm0]
  ext r
  simp [Submodule.mem_colon_singleton]

theorem core [IsNoetherianRing R] (n : ℕ) :
    ∀ {K F M : Type*} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
      [Module.Finite R F] [AddCommGroup M] [Module R M]
      (f : K →ₗ[R] F) (g : F →ₗ[R] M), Function.Injective f → Function.Exact f g →
      Function.Surjective g →
      (n : ℕ∞) ≤ Module.depth R F → (n : ℕ∞) ≤ Module.depth R M + 1 →
      (n : ℕ∞) ≤ Module.depth R K := by
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro K F M _ _ _ _ _ _ _ f g hf hfg hg hF hM

    have hF1 : 1 ≤ Module.depth R F := le_trans (by simp) hF
    obtain ⟨x, hxm, hxF⟩ := exists_isSMulRegular_of_one_le_depth hF1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    ·
      have hxK : IsSMulRegular K x := hxF.of_injective f hf
      have h1 : IsWeaklyRegular K [x] := (isWeaklyRegular_singleton_iff K x).mpr hxK
      simpa using length_le_depth h1 (by simpa using hxm)
    ·
      haveI : Module.Finite R M := Module.Finite.of_surjective g hg
      have hM1 : 1 ≤ Module.depth R M := by
        have h1 : ((n : ℕ) : ℕ∞) + 1 ≤ Module.depth R M + 1 := by
          simpa [Nat.cast_succ] using hM
        have h2 : (n : ℕ∞) ≤ Module.depth R M := (ENat.add_le_add_iff_right ENat.one_ne_top).mp h1
        exact le_trans (by exact_mod_cast hn) h2
      obtain ⟨y, hym, hyM⟩ := exists_isSMulRegular_of_one_le_depth hM1
      obtain ⟨z, hzm, hzF, hzM⟩ :=
        Module.exists_mem_maximalIdeal_isSMulRegular_isSMulRegular F M
          (not_isAssociatedPrime_of_isSMulRegular hxm hxF)
          (not_isAssociatedPrime_of_isSMulRegular hym hyM)
      have hzK : IsSMulRegular K z := hzF.of_injective f hf

      let f' := QuotSMulTop.map z f
      let g' := QuotSMulTop.map z g
      have hf' : Function.Injective f' := by
        have h0 : Function.Exact (0 : K →ₗ[R] K) f := by
          intro k
          simp only [LinearMap.zero_apply, Set.mem_range, exists_const]
          constructor
          · intro hk
            exact (hf (by simpa using hk) : k = 0) ▸ rfl
          · rintro rfl; simp
        have := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last h0 hfg hzM
        rw [map_zero] at this
        rw [← LinearMap.ker_eq_bot, this.linearMap_ker_eq]
        simp
      have hfg' : Function.Exact f' g' := QuotSMulTop.map_exact z hfg hg
      have hg' : Function.Surjective g' := QuotSMulTop.map_surjective z hg
      haveI : Module.Finite R (QuotSMulTop z F) :=
        inferInstanceAs (Module.Finite R (F ⧸ _))
      have hKf : Module.Finite R K := Module.Finite.of_injective f hf

      have eF := Module.depth_quotSMulTop_succ_eq F hzm hzF
      have eM := Module.depth_quotSMulTop_succ_eq M hzm hzM
      have eK := Module.depth_quotSMulTop_succ_eq K hzm hzK
      have hF' : (n : ℕ∞) ≤ Module.depth R (QuotSMulTop z F) := by
        have : ((n : ℕ) : ℕ∞) + 1 ≤ Module.depth R (QuotSMulTop z F) + 1 := by
          rw [eF]; simpa [Nat.cast_succ] using hF
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp this
      have hM' : (n : ℕ∞) ≤ Module.depth R (QuotSMulTop z M) + 1 := by
        rw [eM]
        have : ((n : ℕ) : ℕ∞) + 1 ≤ Module.depth R M + 1 := by simpa [Nat.cast_succ] using hM
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp this
      have hK' := ih f' g' hf' hfg' hg' hF' hM'
      rw [← eK]
      simpa [Nat.cast_succ] using add_le_add_right hK' 1

theorem min_depth_depth_add_one_le_depth_of_exact
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {K F M : Type*} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
    [Module.Finite R F] [AddCommGroup M] [Module R M]
    (f : K →ₗ[R] F) (g : F →ₗ[R] M) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    min (Module.depth R F) (Module.depth R M + 1) ≤ Module.depth R K := by

  rcases eq_or_ne (Module.depth R K) ⊤ with hK | hK
  · simp [hK]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hK
  by_contra hlt
  push Not at hlt
  rw [← hm] at hlt
  have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ min (Module.depth R F) (Module.depth R M + 1) := by
    have := (ENat.add_one_le_iff (ENat.coe_ne_top m)).mpr hlt
    simpa [Nat.cast_succ] using this
  have := core (R := R) (m + 1) f g hf hfg hg (h1.trans (min_le_left _ _))
    (h1.trans (min_le_right _ _))
  rw [← hm] at this
  have h2 : (m + 1 : ℕ) ≤ m := by exact_mod_cast this
  omega

end AuslanderBuchsbaumUFD.DepthLemma

namespace AuslanderBuchsbaumUFD
namespace StablyFree

def HasFiniteFreeResolution (R : Type u) [CommRing R] : ℕ → (K : Type u) → [AddCommGroup K] → [Module R K] → Prop
  | 0, K, _, _ => Module.Finite R K ∧ Module.Free R K
  | n + 1, K, _, _ => ∃ (k : ℕ) (f : (Fin k → R) →ₗ[R] K),
      Function.Surjective f ∧ HasFiniteFreeResolution R n (LinearMap.ker f)

variable {R : Type u} [CommRing R]

lemma hasFiniteFreeResolution_zero_iff (K : Type u) [AddCommGroup K] [Module R K] :
    HasFiniteFreeResolution R 0 K ↔ Module.Finite R K ∧ Module.Free R K := Iff.rfl

lemma hasFiniteFreeResolution_succ_iff (n : ℕ) (K : Type u) [AddCommGroup K] [Module R K] :
    HasFiniteFreeResolution R (n + 1) K ↔ ∃ (k : ℕ) (f : (Fin k → R) →ₗ[R] K),
      Function.Surjective f ∧ HasFiniteFreeResolution R n (LinearMap.ker f) := Iff.rfl

lemma HasFiniteFreeResolution.congr : ∀ (n : ℕ) {K K' : Type u} [AddCommGroup K] [Module R K]
    [AddCommGroup K'] [Module R K'] (_e : K ≃ₗ[R] K'), HasFiniteFreeResolution R n K → HasFiniteFreeResolution R n K'
  | 0, K, K', _, _, _, _, e, h => by
    rw [hasFiniteFreeResolution_zero_iff] at h ⊢
    obtain ⟨h1, h2⟩ := h
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  | n + 1, K, K', _, _, _, _, e, h => by
    rw [hasFiniteFreeResolution_succ_iff] at h ⊢
    obtain ⟨k, f, hf, hK⟩ := h
    refine ⟨k, e.toLinearMap ∘ₗ f, e.surjective.comp hf, ?_⟩
    have hker : LinearMap.ker (e.toLinearMap ∘ₗ f) = LinearMap.ker f := LinearEquiv.ker_comp e f
    exact HasFiniteFreeResolution.congr n (LinearEquiv.ofEq _ _ hker.symm) hK

section depth

variable [IsLocalRing R]

lemma length_le_depth {M : Type*} [AddCommGroup M] [Module R M] {rs : List R}
    (h1 : IsWeaklyRegular M rs) (h2 : ∀ r ∈ rs, r ∈ maximalIdeal R) :
    (rs.length : ℕ∞) ≤ Module.depth R M :=
  le_sSup ⟨rs, h1, h2, rfl⟩

lemma exists_isWeaklyRegular_of_le_depth {M : Type*} [AddCommGroup M] [Module R M] (n : ℕ)
    (h : (n : ℕ∞) ≤ Module.depth R M) :
    ∃ rs : List R, IsWeaklyRegular M rs ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ n ≤ rs.length := by
  by_contra hcon
  push Not at hcon
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (hcon [] (IsWeaklyRegular.nil R M) (by simp)) (by simp)
  · have : Module.depth R M ≤ ((n - 1 : ℕ) : ℕ∞) := by
      apply sSup_le
      rintro _ ⟨rs, h1, h2, rfl⟩
      have := hcon rs h1 h2
      exact_mod_cast (by omega : rs.length ≤ n - 1)
    have h' : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := h.trans this
    have : n ≤ n - 1 := by exact_mod_cast h'
    omega

lemma depth_eq_top_of_subsingleton (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] :
    Module.depth R M = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
  have h1 : IsWeaklyRegular M (List.replicate n (0 : R)) := by
    rw [isWeaklyRegular_iff]
    intro i _ a b _
    exact Subsingleton.elim a b
  have h2 : ∀ r ∈ List.replicate n (0 : R), r ∈ maximalIdeal R := by
    intro r hr
    rw [List.eq_of_mem_replicate hr]
    exact zero_mem _
  simpa using length_le_depth h1 h2

lemma le_depth_pi [IsRegularLocalRing R] (d : ℕ) (hd : ringKrullDim R = d) (k : ℕ) :
    (d : ℕ∞) ≤ Module.depth R (Fin k → R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [depth_eq_top_of_subsingleton]; exact le_top
  · haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    haveI : Nontrivial (Fin k → R) := Function.nontrivial
    have hR : Module.depth R R = d := by
      have := IsRegularLocalRing.depth_self_eq_ringKrullDim R
      rw [hd] at this
      exact_mod_cast this
    obtain ⟨rs, h1, h2, h3⟩ := exists_isWeaklyRegular_of_le_depth (R := R) (M := R) d hR.ge
    have h1' : IsWeaklyRegular (Fin k → R) rs := (isWeaklyRegular_of_free).mpr h1
    exact le_trans (by exact_mod_cast h3) (length_le_depth h1' h2)

end depth

section syzygy

variable [IsRegularLocalRing R]

theorem hasFiniteFreeResolution_of_le_depth (d : ℕ) (hd : ringKrullDim R = d) :
    ∀ n : ℕ, n ≤ d → ∀ (K : Type u) [AddCommGroup K] [Module R K] [Module.Finite R K],
      ((d - n : ℕ) : ℕ∞) ≤ Module.depth R K → HasFiniteFreeResolution R n K := by
  intro n
  induction n with
  | zero =>
    intro _ K _ _ _ hK
    rw [hasFiniteFreeResolution_zero_iff]
    refine ⟨inferInstance, ?_⟩
    rcases subsingleton_or_nontrivial K with hs | hs
    · exact Module.Free.of_subsingleton R K
    · apply Module.free_of_depth_eq_ringKrullDim_of_isRegularLocalRing R K
      have h1 : (.some (Module.depth R K) : WithBot ℕ∞) ≤ ringKrullDim R := Module.depth_le_ringKrullDim
      rw [hd] at h1 ⊢
      have h1' : Module.depth R K ≤ d := by exact_mod_cast h1
      have h2 : (d : ℕ∞) ≤ Module.depth R K := by simpa using hK
      have : Module.depth R K = d := le_antisymm h1' h2
      rw [this]; rfl
  | succ n ih =>
    intro hn K _ _ _ hK
    rw [hasFiniteFreeResolution_succ_iff]
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R K
    refine ⟨k, f, hf, ih (by omega) _ ?_⟩
    have hDL := AuslanderBuchsbaumUFD.DepthLemma.min_depth_depth_add_one_le_depth_of_exact (LinearMap.ker f).subtype f
      (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map f) hf
    refine le_trans (le_min ?_ ?_) hDL
    · exact le_trans (by exact_mod_cast (Nat.sub_le d n)) (le_depth_pi d hd k)
    · have : ((d - n : ℕ) : ℕ∞) = ((d - (n + 1) : ℕ) : ℕ∞) + 1 := by
        norm_cast; omega
      rw [this]
      exact add_le_add hK le_rfl

theorem hasFiniteFreeResolution_of_ringKrullDim_eq (d : ℕ) (hd : ringKrullDim R = d) (K : Type u) [AddCommGroup K] [Module R K]
    [Module.Finite R K] : HasFiniteFreeResolution R d K :=
  hasFiniteFreeResolution_of_le_depth d hd d le_rfl K (by simp)

end syzygy

section stablyFree

variable (S : Type v) [CommRing S] [Algebra R S]

noncomputable def kerBaseChangeEquiv [Module.Flat R S] {K : Type w} [AddCommGroup K] [Module R K]
    {k : ℕ} (f : (Fin k → R) →ₗ[R] K) :
    S ⊗[R] (LinearMap.ker f) ≃ₗ[S] LinearMap.ker (f.baseChange S) := by
  let φ : S ⊗[R] (LinearMap.ker f) →ₗ[S] S ⊗[R] (Fin k → R) := (LinearMap.ker f).subtype.baseChange S
  have hφ : ∀ x, φ x ∈ LinearMap.ker (f.baseChange S) := by
    intro x
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      LinearMap.comp_ker_subtype, LinearMap.baseChange_zero, LinearMap.zero_apply]
  refine LinearEquiv.ofBijective (LinearMap.codRestrict (LinearMap.ker (f.baseChange S)) φ hφ) ⟨?_, ?_⟩
  · intro a b hab
    have hab' : φ a = φ b := by simpa using congrArg Subtype.val hab
    have hinj : Function.Injective ((LinearMap.ker f).subtype.lTensor S) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
    apply hinj
    simpa [φ, LinearMap.baseChange_eq_ltensor] using hab'
  · rintro ⟨y, hy⟩
    have hex := Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map f)
    have hy' : y ∈ LinearMap.ker (f.lTensor S) := by
      rw [LinearMap.mem_ker] at hy ⊢
      rwa [← LinearMap.baseChange_eq_ltensor]
    obtain ⟨x, hx⟩ := (hex y).mp hy'
    refine ⟨x, Subtype.ext ?_⟩
    simp only [LinearMap.codRestrict_apply]
    rw [← hx, ← LinearMap.baseChange_eq_ltensor]

variable {S} in

lemma step [Module.Flat R S] {K : Type w} [AddCommGroup K] [Module R K] {k : ℕ}
    (f : (Fin k → R) →ₗ[R] K) (hf : Function.Surjective f)
    [Module.Projective S (S ⊗[R] K)] :
    Module.Projective S (S ⊗[R] (LinearMap.ker f)) ∧
      (Module.IsStablyFree S (S ⊗[R] (LinearMap.ker f)) → Module.IsStablyFree S (S ⊗[R] K)) := by

  let e := kerBaseChangeEquiv S f
  let ι : S ⊗[R] (LinearMap.ker f) →ₗ[S] S ⊗[R] (Fin k → R) :=
    (LinearMap.ker (f.baseChange S)).subtype ∘ₗ e.toLinearMap
  let π : S ⊗[R] (Fin k → R) →ₗ[S] S ⊗[R] K := f.baseChange S
  have hι : Function.Injective ι := (Submodule.injective_subtype _).comp e.injective
  have hπ : Function.Surjective π := by
    simpa [π, LinearMap.baseChange_eq_ltensor] using LinearMap.lTensor_surjective S hf
  have hιπ : Function.Exact ι π := by
    have h0 : Function.Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
    intro y
    rw [h0 y]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨e.symm z, by simp [ι]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, rfl⟩

  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π (LinearMap.id) hπ
  obtain ⟨E, hE1, hE2⟩ := (hιπ.splitSurjectiveEquiv hι) ⟨σ, hσ⟩

  haveI : Module.Free S (S ⊗[R] (Fin k → R)) := inferInstance
  have hproj : Module.Projective S (S ⊗[R] (LinearMap.ker f)) := by
    refine Module.Projective.of_split (E.symm.toLinearMap ∘ₗ LinearMap.inl S _ _)
      (LinearMap.fst S _ _ ∘ₗ E.toLinearMap) ?_
    ext x
    simp
  refine ⟨hproj, fun hsf => ?_⟩
  obtain ⟨N, _, _, _, _, hfree⟩ := Module.IsStablyFree.exist_free_prod S (S ⊗[R] (LinearMap.ker f))
  haveI := hfree
  haveI : Module.Finite S (S ⊗[R] (LinearMap.ker f)) :=
    Module.Finite.of_surjective
      (LinearMap.fst S (S ⊗[R] (LinearMap.ker f)) (S ⊗[R] K) ∘ₗ E.toLinearMap)
      (fun x => ⟨E.symm (x, 0), by simp⟩)

  let E' : ((S ⊗[R] K) × ((S ⊗[R] (LinearMap.ker f)) × N)) ≃ₗ[S]
      ((S ⊗[R] (Fin k → R)) × N) :=
    (LinearEquiv.prodAssoc S (S ⊗[R] K) (S ⊗[R] (LinearMap.ker f)) N).symm ≪≫ₗ
      ((LinearEquiv.prodComm S (S ⊗[R] K) (S ⊗[R] (LinearMap.ker f))).prodCongr
        (LinearEquiv.refl S N)) ≪≫ₗ
      (E.symm.prodCongr (LinearEquiv.refl S N))
  haveI : Module.Free S ((S ⊗[R] K) × ((S ⊗[R] (LinearMap.ker f)) × N)) := Module.Free.of_equiv E'.symm
  exact Module.IsStablyFree.of_free_prod S (S ⊗[R] K) ((S ⊗[R] (LinearMap.ker f)) × N)

theorem isStablyFree_of_hasFiniteFreeResolution [Module.Flat R S] :
    ∀ (n : ℕ) (K : Type u) [AddCommGroup K] [Module R K] [Module.Projective S (S ⊗[R] K)],
      HasFiniteFreeResolution R n K → Module.IsStablyFree S (S ⊗[R] K) := by
  intro n
  induction n with
  | zero =>
    intro K _ _ _ hK
    rw [hasFiniteFreeResolution_zero_iff] at hK
    obtain ⟨_, _⟩ := hK
    infer_instance
  | succ n ih =>
    intro K _ _ _ hK
    rw [hasFiniteFreeResolution_succ_iff] at hK
    obtain ⟨k, f, hf, hK'⟩ := hK
    obtain ⟨hproj, hstep⟩ := step (S := S) f hf
    exact hstep (ih _ hK')

end stablyFree

theorem isStablyFree_baseChange (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (S : Type v) [CommRing S] [Algebra R S] [Module.Flat R S]
    (M : Type w) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective S (S ⊗[R] M)] :
    Module.IsStablyFree S (S ⊗[R] M) := by

  set d : ℕ := (maximalIdeal R).spanFinrank with hd
  have hdim : ringKrullDim R = d := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm

  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨hproj, hstep⟩ := step (S := S) f hf
  haveI := hproj
  refine hstep (isStablyFree_of_hasFiniteFreeResolution S d _ ?_)

  exact hasFiniteFreeResolution_of_ringKrullDim_eq d hdim _

end AuslanderBuchsbaumUFD.StablyFree

namespace AuslanderBuchsbaumUFD

section idealLoc

variable {A : Type*} [CommRing A] (M : Submonoid A) (B : Type*) [CommRing B] [Algebra A B]
  [IsLocalization M B]

noncomputable def tensorIdealEquivMap (I : Ideal A) :
    B ⊗[A] I ≃ₗ[B] (I.map (algebraMap A B) : Ideal B) :=
  have hbc : IsBaseChange B (I.toLocalized' B M (Algebra.linearMap A B)) :=
    IsLocalizedModule.isBaseChange M B _
  hbc.equiv ≪≫ₗ LinearEquiv.ofEq _ _ (Ideal.localized'_eq_map B M I)

end idealLoc

section principal

variable {S : Type*} [CommRing S]

noncomputable def linearEquivOfSpanSingleton [IsDomain S] {π : S} (hπ : π ≠ 0) :
    (Ideal.span {π} : Ideal S) ≃ₗ[S] S :=
  (LinearEquiv.toSpanNonzeroSingleton S S π hπ).symm

lemma isPrincipal_of_linearEquiv (P : Ideal S) (e : P ≃ₗ[S] S) : P.IsPrincipal := by
  refine ⟨⟨(e.symm 1 : S), le_antisymm ?_ ?_⟩⟩
  · intro p hp
    have : (⟨p, hp⟩ : P) = e ⟨p, hp⟩ • e.symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    have h2 : p = e ⟨p, hp⟩ * (e.symm 1 : S) := by
      simpa using congrArg Subtype.val this
    rw [h2]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le (α := S) (I := P) (s := {(e.symm 1 : S)}), Set.singleton_subset_iff]
    exact (e.symm 1).2

end principal

theorem ufd_of_heightOne_principal (S : Type*) [CommRing S] [IsDomain S] [IsNoetherianRing S]
    (h : ∀ P : Ideal S, P.IsPrime → P ≠ ⊥ → P.height ≤ 1 → P.IsPrincipal) :
    UniqueFactorizationMonoid S := by
  refine (UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime).mpr fun I hI hIp => ?_
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨P, hPmin, hPI⟩ := Ideal.exists_minimalPrimes_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI) : Ideal.span {a} ≤ I)
  haveI hPp : P.IsPrime := hPmin.1.1
  have haP : a ∈ P := hPmin.1.2 (Ideal.subset_span rfl)
  have hP0 : P ≠ ⊥ := fun h0 => ha0 (by simpa [h0] using haP)
  have hPh : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hPmin
  obtain ⟨π, hπ⟩ := (h P hPp hP0 hPh).principal
  have hπP : P = Ideal.span {π} := hπ
  have hπ0 : π ≠ 0 := by rintro rfl; exact hP0 (by simp [hπP])
  refine ⟨π, hPI (hπP ▸ Ideal.subset_span rfl), ?_⟩
  exact (Ideal.span_singleton_prime hπ0).mp (hπP ▸ hPp)

section locallyPrincipal

variable {S : Type u} [CommRing S] [IsDomain S] (P : Ideal S) (hP0 : P ≠ ⊥)
  (hloc : ∀ (Q : Ideal S) [Q.IsPrime], (P.map (algebraMap S (Localization.AtPrime Q))).IsPrincipal)

include hP0 hloc

lemma nonempty_linearEquiv_localization (Q : Ideal S) [Q.IsPrime] :
    Nonempty ((P.map (algebraMap S (Localization.AtPrime Q)) : Ideal (Localization.AtPrime Q))
      ≃ₗ[Localization.AtPrime Q] Localization.AtPrime Q) := by
  obtain ⟨π, hπ⟩ := (hloc Q).principal
  have hinj : Function.Injective (algebraMap S (Localization.AtPrime Q)) :=
    IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors
  have hπ0 : π ≠ 0 := by
    rintro rfl
    obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    have : algebraMap S (Localization.AtPrime Q) a ∈ P.map (algebraMap S _) := Ideal.mem_map_of_mem _ haP
    rw [hπ, Submodule.span_singleton_eq_bot.mpr rfl] at this
    exact ha0 (hinj (by simpa using this))
  rw [show P.map (algebraMap S (Localization.AtPrime Q)) = Ideal.span {π} from hπ]
  exact ⟨linearEquivOfSpanSingleton hπ0⟩

lemma projective [IsNoetherianRing S] : Module.Projective S P := by
  haveI : Module.FinitePresentation S P := Module.finitePresentation_of_finite S P
  refine Module.projective_of_localization_maximal fun Q hQ => ?_
  haveI := hQ
  obtain ⟨e⟩ := nonempty_linearEquiv_localization P hP0 hloc Q
  let Sq := Localization.AtPrime Q
  have eL : Sq ⊗[S] P ≃ₗ[Sq] LocalizedModule Q.primeCompl P :=
    (IsLocalizedModule.isBaseChange Q.primeCompl Sq (LocalizedModule.mkLinearMap Q.primeCompl P)).equiv
  exact Module.Projective.of_equiv (eL.symm ≪≫ₗ tensorIdealEquivMap Q.primeCompl Sq P ≪≫ₗ e).symm

lemma invertible [IsNoetherianRing S] : Module.Invertible S P := by
  haveI := projective P hP0 hloc
  refine Module.Invertible.of_projective_of_forall_finrank_eq_one P fun K _ _ => ?_

  let q : Ideal S := RingHom.ker (algebraMap S K)
  haveI : q.IsPrime := RingHom.ker_isPrime _
  let Sq := Localization.AtPrime q
  have hunit : ∀ y : q.primeCompl, IsUnit (algebraMap S K y) := by
    intro y
    have : algebraMap S K y ≠ 0 := fun h => y.2 (by simpa [q, RingHom.mem_ker] using h)
    exact isUnit_iff_ne_zero.mpr this
  letI : Algebra Sq K := (IsLocalization.lift (M := q.primeCompl) hunit).toAlgebra
  haveI : IsScalarTower S Sq K := IsScalarTower.of_algebraMap_eq fun s => by
    simp [RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq]
  obtain ⟨e⟩ := nonempty_linearEquiv_localization P hP0 hloc q
  let e₁ : Sq ⊗[S] P ≃ₗ[Sq] Sq := tensorIdealEquivMap q.primeCompl Sq P ≪≫ₗ e
  let e₂ : K ⊗[S] P ≃ₗ[K] K :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange S Sq K K P).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) e₁ ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid Sq K K
  rw [e₂.finrank_eq, Module.finrank_self]

lemma isPrincipal_of_isStablyFree [IsNoetherianRing S] [Module.IsStablyFree S P] : P.IsPrincipal := by
  haveI := invertible P hP0 hloc
  haveI := Module.free_of_isStablyFree_of_invertible S P
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv (R := S) (M := P)).mp inferInstance
  exact isPrincipal_of_linearEquiv P e

end locallyPrincipal

section regular

variable {R : Type u} [CommRing R]

lemma isRegularRing_localization [IsRegularRing R] (M : Submonoid R) :
    IsRegularRing (Localization M) := by
  haveI : IsNoetherianRing (Localization M) := IsLocalization.isNoetherianRing M _ inferInstance
  refine (isRegularRing_iff).mpr fun p hp => ?_
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M p).toRingEquiv

end regular

section induction

lemma exists_prime_mem_maximalIdeal (R : Type u) [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (h : maximalIdeal R ≠ ⊥) : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ Prime x := by

  have hlt : maximalIdeal R ^ 2 < maximalIdeal R := by
    refine lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) fun heq => h ?_
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
      (IsNoetherian.noetherian _) (le_of_eq ?_) (IsLocalRing.maximalIdeal_le_jacobson _)
    rw [Ideal.smul_eq_mul, ← pow_two, heq]
  obtain ⟨x, hxm, hx2⟩ := SetLike.exists_of_lt hlt
  refine ⟨x, hxm, hx2, ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; exact hx2 (zero_mem _)

  have hxu : ¬ IsUnit x := (IsLocalRing.mem_maximalIdeal x).mp hxm
  haveI : Nontrivial (R ⧸ Ideal.span {x}) :=
    Ideal.Quotient.nontrivial_iff.mpr (by simpa [Ideal.span_singleton_eq_top] using hxu)
  haveI : IsLocalRing (R ⧸ Ideal.span {x}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hmin : ∀ p ∈ minimalPrimes R, x ∉ p := by
    intro p hp
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hp
    subst hp
    simpa using hx0
  have hreg := (IsRegularLocalRing.quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem
    R hxm hx2 hmin).1
  haveI := IsRegularLocalRing.isDomain (R ⧸ Ideal.span {x})
  have : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  exact (Ideal.span_singleton_prime hx0).mp this

theorem ufd_of_ringKrullDim_le (d : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [IsRegularRing R],
      ringKrullDim R ≤ d → UniqueFactorizationMonoid R := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro R _ _ _ _ hd
  haveI : IsRegularLocalRing R := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  by_cases hm : maximalIdeal R = ⊥
  ·
    refine UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr fun I hI hIp => ?_
    exact absurd (le_bot_iff.mp (hm ▸ IsLocalRing.le_maximalIdeal hIp.ne_top)) hI
  obtain ⟨x, hxm, -, hx⟩ := exists_prime_mem_maximalIdeal R hm
  have hx0 : x ≠ 0 := hx.ne_zero

  let S := Localization.Away x
  haveI : IsDomain S :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)
  haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing (Submonoid.powers x) S inferInstance
  haveI : Module.Flat R S := IsLocalization.flat S (Submonoid.powers x)
  suffices UniqueFactorizationMonoid S from
    UniqueFactorizationMonoid.of_isLocalization_away_of_prime hx S

  have hdimR : ((maximalIdeal R).height : WithBot ℕ∞) ≤ d := by
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim]; exact hd
  have hdimR' : (maximalIdeal R).height ≤ d := by exact_mod_cast hdimR

  have hSQ : ∀ (Q : Ideal S) [Q.IsPrime], UniqueFactorizationMonoid (Localization.AtPrime Q) := by
    intro Q hQ
    let q : Ideal R := Q.comap (algebraMap R S)
    haveI hq : q.IsPrime := Ideal.comap_isPrime _ Q
    have hxq : x ∉ q := fun hxq =>
      hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hxq (IsLocalization.Away.algebraMap_isUnit x))
    have hqm : q < maximalIdeal R :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hq.ne_top) fun h => hxq (h ▸ hxm)
    have hlt : q.height < (maximalIdeal R).height :=
      Ideal.height_strict_mono_of_isPrime_of_isPrime hqm
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := q))
    have hnd : n < d := by
      have : (n : ℕ∞) < d := by rw [hn]; exact lt_of_lt_of_le hlt hdimR'
      exact_mod_cast this
    haveI : IsRegularRing (Localization.AtPrime q) := isRegularRing_localization q.primeCompl
    have hdimq : ringKrullDim (Localization.AtPrime q) ≤ n := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q), ← hn]
      rfl
    have hufd := ih n hnd (Localization.AtPrime q) hdimq
    exact MulEquiv.uniqueFactorizationMonoid
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers x) Q).toMulEquiv
      hufd

  refine ufd_of_heightOne_principal S fun P hPp hP0 hPh => ?_

  have hloc : ∀ (Q : Ideal S) [Q.IsPrime],
      (P.map (algebraMap S (Localization.AtPrime Q))).IsPrincipal := by
    intro Q hQ
    by_cases hPQ : P ≤ Q
    · haveI := hSQ Q
      have hdisj : Disjoint (Q.primeCompl : Set S) (P : Set S) := by
        rw [Set.disjoint_left]
        intro s hs hsP
        exact hs (hPQ hsP)
      haveI hP' : (P.map (algebraMap S (Localization.AtPrime Q))).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl _ P hPp hdisj
      have hinj : Function.Injective (algebraMap S (Localization.AtPrime Q)) :=
        IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors
      have hP'0 : P.map (algebraMap S (Localization.AtPrime Q)) ≠ ⊥ := by
        obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
        intro h0
        have : algebraMap S (Localization.AtPrime Q) a ∈ P.map (algebraMap S _) :=
          Ideal.mem_map_of_mem _ haP
        rw [h0, Ideal.mem_bot] at this
        exact ha0 (hinj (by simpa using this))
      obtain ⟨π, hπP, hπ⟩ := hP'.exists_mem_prime_of_ne_bot hP'0
      have hle : Ideal.span {π} ≤ P.map (algebraMap S (Localization.AtPrime Q)) :=
        (Ideal.span_singleton_le_iff_mem _).mpr hπP
      haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
      have hh : (P.map (algebraMap S (Localization.AtPrime Q))).height ≤ (Ideal.span {π}).height := by
        rw [IsLocalization.height_map_of_disjoint Q.primeCompl P hdisj]
        refine hPh.trans ?_
        exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
      have heq := Ideal.eq_of_le_of_height_le (I := Ideal.span {π}) hle hh
      exact ⟨⟨π, heq.symm⟩⟩
    · obtain ⟨s, hsP, hsQ⟩ := Set.not_subset.mp hPQ
      have htop : P.map (algebraMap S (Localization.AtPrime Q)) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hsP)
          (IsLocalization.map_units (M := Q.primeCompl) _ ⟨s, hsQ⟩)
      rw [htop]
      exact ⟨⟨1, by simp⟩⟩

  let 𝔭 : Ideal R := P.comap (algebraMap R S)
  have hmap : 𝔭.map (algebraMap R S) = P := IsLocalization.map_under (Submonoid.powers x) S P
  haveI := projective P hP0 hloc
  let eP : S ⊗[R] 𝔭 ≃ₗ[S] P :=
    tensorIdealEquivMap (Submonoid.powers x) S 𝔭 ≪≫ₗ LinearEquiv.ofEq _ _ (by rw [hmap])
  haveI : Module.Projective S (S ⊗[R] 𝔭) := Module.Projective.of_equiv eP.symm
  haveI : Module.IsStablyFree S (S ⊗[R] 𝔭) :=
    AuslanderBuchsbaumUFD.StablyFree.isStablyFree_baseChange R S 𝔭
  haveI : Module.IsStablyFree S P := Module.IsStablyFree.equiv eP
  exact isPrincipal_of_isStablyFree P hP0 hloc

end induction

end AuslanderBuchsbaumUFD

open AuslanderBuchsbaumUFD IsLocalRing in

theorem solution
    (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R] [IsRegularRing R] :
    UniqueFactorizationMonoid R := by
  haveI : IsRegularLocalRing R := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  refine ufd_of_ringKrullDim_le (maximalIdeal R).spanFinrank R (le_of_eq ?_)
  exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
end S_IsRegularRing_uniqueFactorizationMonoid_of_isLocalRing
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType

set_option autoImplicit false

theorem IsRegularRing.uniqueFactorizationMonoid_of_isLocalRing
    (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R] [IsRegularRing R] :
    UniqueFactorizationMonoid R := by p2m_exact_reverting @_root_.FermatProofs.S_IsRegularRing_uniqueFactorizationMonoid_of_isLocalRing.solution
end
