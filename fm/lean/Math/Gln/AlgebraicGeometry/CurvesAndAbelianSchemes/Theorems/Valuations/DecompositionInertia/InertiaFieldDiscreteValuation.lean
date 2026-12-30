import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.FreyCurve.Ramification
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois

set_option autoImplicit false

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 1600000

open scoped NumberField Pointwise

noncomputable section

namespace B6Inertia

scoped instance instNormal_rat : Normal ℚ (AlgebraicClosure ℚ) := by
  have h : @Normal ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) := inferInstance
  exact h

scoped instance instAlgebraIsAlgebraic_rat : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
  have h : @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) :=
    inferInstance
  exact h

scoped instance instAlgebraIsSeparable_rat : Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) := by
  have h : @Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) :=
    inferInstance
  exact h

scoped instance instAlgebraIsIntegral_rat : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) :=
  Algebra.isAlgebraic_iff_isIntegral.mp inferInstance

scoped instance instIsGalois_rat : IsGalois ℚ (AlgebraicClosure ℚ) := ⟨⟩

scoped instance instNumberField_intermediateField (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ L] : NumberField L where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  to_finiteDimensional := inferInstance

end B6Inertia
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.B6Inertia"

namespace ValuationSubring
p2m_export "ValuationSubring" "comap coe_mem_nonunits_iff mem_comap smul_mem_pointwise_smul_iff inertiaSubgroup toSubring ext nonunits mem_nonunits_iff valuation_le_one mk smul_mem_pointwise_smul valuation_lt_one_iff mem_pointwise_smul_iff_inv_smul_mem decompositionSubgroup valuation_le_one_iff algebra valuation inclusion LiesOverPrime inertiaSubgroupIn"
p2m_open "ValuationSubring"

section Integers

variable (A : ValuationSubring (AlgebraicClosure ℚ))

private theorem _root_.ValuationSubring.mem_of_isIntegral_int {b : AlgebraicClosure ℚ} (hb : IsIntegral ℤ b) : b ∈ A := by
  have hbA : IsIntegral A b := by
    obtain ⟨f, hf, hfb⟩ := hb
    refine ⟨f.map (Int.castRingHom A), hf.map _, ?_⟩
    rw [Polynomial.eval₂_map,
      show (algebraMap A (AlgebraicClosure ℚ)).comp (Int.castRingHom A) =
        algebraMap ℤ (AlgebraicClosure ℚ) from RingHom.ext_int _ _]
    exact hfb
  obtain ⟨y, hy⟩ :=
    (IsIntegrallyClosed.isIntegral_iff (R := A) (K := AlgebraicClosure ℚ)).mp hbA
  rw [← hy]
  exact y.2

p2m_export "ValuationSubring" "mem_of_isIntegral_int"

private theorem _root_.ValuationSubring.coe_integralClosure_mem (b : integralClosure ℤ (AlgebraicClosure ℚ)) :
    (b : AlgebraicClosure ℚ) ∈ A :=
  A.mem_of_isIntegral_int b.2

p2m_export "ValuationSubring" "coe_integralClosure_mem"
variable (L : IntermediateField ℚ (AlgebraicClosure ℚ))

private theorem _root_.ValuationSubring.algebraMap_ringOfIntegers_mem (x : 𝓞 L) :
    algebraMap L (AlgebraicClosure ℚ) (x : L) ∈ A :=
  A.mem_of_isIntegral_int
    (map_isIntegral_int (algebraMap L (AlgebraicClosure ℚ))
      (NumberField.RingOfIntegers.isIntegral_coe x))

p2m_export "ValuationSubring" "algebraMap_ringOfIntegers_mem"

private theorem _root_.ValuationSubring.valuation_algebraMap_ringOfIntegers_le_one (x : 𝓞 L) :
    A.valuation (algebraMap L (AlgebraicClosure ℚ) (x : L)) ≤ 1 :=
  (A.valuation_le_one_iff _).mpr (A.algebraMap_ringOfIntegers_mem L x)

p2m_export "ValuationSubring" "valuation_algebraMap_ringOfIntegers_le_one"

private def _root_.ValuationSubring.ringOfIntegersToValuationSubring : 𝓞 L →+* A :=
  ((algebraMap L (AlgebraicClosure ℚ)).comp (algebraMap (𝓞 L) L)).codRestrict A.toSubring
    (fun x => A.algebraMap_ringOfIntegers_mem L x)

p2m_export "ValuationSubring" "ringOfIntegersToValuationSubring"
@[scoped simp] theorem coe_ringOfIntegersToValuationSubring (x : 𝓞 L) :
    (A.ringOfIntegersToValuationSubring L x : AlgebraicClosure ℚ) =
      algebraMap L (AlgebraicClosure ℚ) (x : L) := rfl

private def _root_.ValuationSubring.primeBelow : Ideal (𝓞 L) :=
  (IsLocalRing.maximalIdeal A).comap (A.ringOfIntegersToValuationSubring L)

p2m_export "ValuationSubring" "primeBelow"
theorem mem_primeBelow_iff {x : 𝓞 L} :
    x ∈ A.primeBelow L ↔ A.valuation (algebraMap L (AlgebraicClosure ℚ) (x : L)) < 1 := by
  rw [primeBelow, Ideal.mem_comap, valuation_lt_one_iff]
  rfl

theorem mem_primeBelow_iff_mem_nonunits {x : 𝓞 L} :
    x ∈ A.primeBelow L ↔ algebraMap L (AlgebraicClosure ℚ) (x : L) ∈ A.nonunits := by
  rw [mem_primeBelow_iff, mem_nonunits_iff]

private theorem _root_.ValuationSubring.notMem_primeBelow_iff {x : 𝓞 L} :
    x ∉ A.primeBelow L ↔ A.valuation (algebraMap L (AlgebraicClosure ℚ) (x : L)) = 1 := by
  rw [mem_primeBelow_iff, not_lt]
  exact ⟨fun h => le_antisymm (A.valuation_algebraMap_ringOfIntegers_le_one L x) h,
    fun h => h.ge⟩

p2m_export "ValuationSubring" "notMem_primeBelow_iff"
private scoped instance _root_.ValuationSubring.primeBelow_isPrime : (A.primeBelow L).IsPrime :=
  Ideal.IsPrime.comap _

p2m_export "ValuationSubring" "primeBelow_isPrime"
variable {p : ℕ}

private theorem _root_.ValuationSubring.natCast_mem_primeBelow (hA : A.LiesOverPrime p) : (p : 𝓞 L) ∈ A.primeBelow L := by
  rw [mem_primeBelow_iff_mem_nonunits]
  change algebraMap L (AlgebraicClosure ℚ) (algebraMap (𝓞 L) L (p : 𝓞 L)) ∈ A.nonunits
  rw [map_natCast, map_natCast]
  exact hA

p2m_export "ValuationSubring" "natCast_mem_primeBelow"
private theorem _root_.ValuationSubring.primeBelow_ne_bot (hp : p.Prime) (hA : A.LiesOverPrime p) : A.primeBelow L ≠ ⊥ := by
  intro h
  have := A.natCast_mem_primeBelow L hA
  rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at this
  exact hp.ne_zero this

p2m_export "ValuationSubring" "primeBelow_ne_bot"
theorem span_natCast_isMaximal (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)).isMaximal
    (by simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero)

private theorem _root_.ValuationSubring.under_int_primeBelow (hp : p.Prime) (hA : A.LiesOverPrime p) :
    (A.primeBelow L).under ℤ = Ideal.span {(p : ℤ)} := by
  refine ((span_natCast_isMaximal hp).eq_of_le (Ideal.IsPrime.under ℤ _).ne_top ?_).symm
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  exact A.natCast_mem_primeBelow L hA

p2m_export "ValuationSubring" "under_int_primeBelow"
theorem primeBelow_liesOver (hp : p.Prime) (hA : A.LiesOverPrime p) :
    (A.primeBelow L).LiesOver (Ideal.span {(p : ℤ)}) :=
  ⟨(A.under_int_primeBelow L hp hA).symm⟩

theorem isMaximal_primeBelow [FiniteDimensional ℚ L] (hp : p.Prime) (hA : A.LiesOverPrime p) :
    (A.primeBelow L).IsMaximal :=
  (A.primeBelow_isPrime L).isMaximal (A.primeBelow_ne_bot L hp hA)

end Integers
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.B6Inertia"

section Localization

variable (A : ValuationSubring (AlgebraicClosure ℚ)) (L : IntermediateField ℚ (AlgebraicClosure ℚ))
  {p : ℕ}

private def _root_.ValuationSubring.heightOneSpectrumBelow (hp : p.Prime) (hA : A.LiesOverPrime p) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
  ⟨A.primeBelow L, inferInstance, A.primeBelow_ne_bot L hp hA⟩

p2m_export "ValuationSubring" "heightOneSpectrumBelow"
@[scoped simp] theorem heightOneSpectrumBelow_asIdeal (hp : p.Prime) (hA : A.LiesOverPrime p) :
    (A.heightOneSpectrumBelow L hp hA).asIdeal = A.primeBelow L := rfl

variable [FiniteDimensional ℚ L]

private theorem _root_.ValuationSubring.exists_mul_eq_of_mem (hp : p.Prime) (hA : A.LiesOverPrime p) (z : L)
    (hz : algebraMap L (AlgebraicClosure ℚ) z ∈ A) :
    ∃ x s : 𝓞 L, s ∉ A.primeBelow L ∧ z * s = x := by
  obtain ⟨n, d, h | h⟩ :=
    (A.heightOneSpectrumBelow L hp hA).exists_primeCompl_mul_eq_or_mul_eq (K := L) z
  · exact ⟨n, d, d.2, h⟩
  · refine ⟨d, n, ?_, h⟩

    have hd : A.valuation (algebraMap L (AlgebraicClosure ℚ) ((d : 𝓞 L) : L)) = 1 :=
      (A.notMem_primeBelow_iff L).mp d.2
    rw [A.notMem_primeBelow_iff L]
    refine le_antisymm (A.valuation_algebraMap_ringOfIntegers_le_one L n) ?_
    have hzle : A.valuation (algebraMap L (AlgebraicClosure ℚ) z) ≤ 1 :=
      (A.valuation_le_one_iff _).mpr hz
    have hprod : A.valuation (algebraMap L (AlgebraicClosure ℚ) z) *
        A.valuation (algebraMap L (AlgebraicClosure ℚ) ((n : 𝓞 L) : L)) = 1 := by
      rw [← map_mul, ← map_mul]
      change A.valuation (algebraMap L (AlgebraicClosure ℚ) (z * algebraMap (𝓞 L) L n)) = 1
      rw [h]
      exact hd
    calc (1 : _) = _ := hprod.symm
      _ ≤ A.valuation (algebraMap L (AlgebraicClosure ℚ) ((n : 𝓞 L) : L)) :=
          mul_le_of_le_one_left' hzle

p2m_export "ValuationSubring" "exists_mul_eq_of_mem"

private theorem _root_.ValuationSubring.mem_of_adicValuation_le_one (hp : p.Prime) (hA : A.LiesOverPrime p) (z : L)
    (hz : (A.heightOneSpectrumBelow L hp hA).valuation L z ≤ 1) :
    algebraMap L (AlgebraicClosure ℚ) z ∈ A := by
  obtain ⟨n, d, h⟩ :=
    (A.heightOneSpectrumBelow L hp hA).exists_primeCompl_mul_eq_of_integer z hz
  have hd : A.valuation (algebraMap L (AlgebraicClosure ℚ) ((d : 𝓞 L) : L)) = 1 :=
    (A.notMem_primeBelow_iff L).mp d.2
  have key : A.valuation (algebraMap L (AlgebraicClosure ℚ) z) *
      A.valuation (algebraMap L (AlgebraicClosure ℚ) ((d : 𝓞 L) : L)) ≤ 1 := by
    rw [← map_mul, ← map_mul]
    change A.valuation (algebraMap L (AlgebraicClosure ℚ) (z * algebraMap (𝓞 L) L d)) ≤ 1
    rw [h]
    exact A.valuation_algebraMap_ringOfIntegers_le_one L n
  rw [hd, mul_one] at key
  exact (A.valuation_le_one_iff _).mp key

p2m_export "ValuationSubring" "mem_of_adicValuation_le_one"

private theorem _root_.ValuationSubring.isEquiv_valuation_comap_adicValuation (hp : p.Prime) (hA : A.LiesOverPrime p) :
    (A.valuation.comap (algebraMap L (AlgebraicClosure ℚ))).IsEquiv
      ((A.heightOneSpectrumBelow L hp hA).valuation L) := by
  refine Valuation.isEquiv_iff_val_le_one.mpr fun {z} => ?_
  rw [Valuation.comap_apply, valuation_le_one_iff]
  constructor
  · intro hz
    obtain ⟨x, s, hs, hzs⟩ := A.exists_mul_eq_of_mem L hp hA z hz
    have hs1 : (A.heightOneSpectrumBelow L hp hA).valuation L ((s : 𝓞 L) : L) = 1 :=
      (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := L)
        (v := A.heightOneSpectrumBelow L hp hA)).mpr hs
    have h := congrArg ((A.heightOneSpectrumBelow L hp hA).valuation L) hzs
    rw [map_mul, hs1, mul_one] at h
    rw [h]
    exact (A.heightOneSpectrumBelow L hp hA).valuation_le_one (K := L) x
  · exact A.mem_of_adicValuation_le_one L hp hA z

p2m_export "ValuationSubring" "isEquiv_valuation_comap_adicValuation"
end Localization
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.B6Inertia"

section Ramification

variable (A : ValuationSubring (AlgebraicClosure ℚ)) (L : IntermediateField ℚ (AlgebraicClosure ℚ))
  [FiniteDimensional ℚ L] {p : ℕ}

omit [FiniteDimensional ℚ L] in
theorem map_span_natCast_eq :
    Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ)}) = Ideal.span {(p : 𝓞 L)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem _root_.ValuationSubring.adicValuation_natCast_eq_exp_neg_ramificationIdx (hp : p.Prime) (hA : A.LiesOverPrime p) :
    (A.heightOneSpectrumBelow L hp hA).valuation L (p : L) =
      WithZero.exp (-(Ideal.ramificationIdx' (Ideal.span {(p : ℤ)}) (A.primeBelow L) : ℤ)) := by
  classical
  have hp0 : (p : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hspan0 : Ideal.span {(p : 𝓞 L)} ≠ ⊥ := by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hp0
  have hmap0 : Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rwa [map_span_natCast_eq]
  rw [show (p : L) = algebraMap (𝓞 L) L (p : 𝓞 L) from (map_natCast _ p).symm,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ hp0, heightOneSpectrumBelow_asIdeal,
    Ideal.count_associates_factors_eq hspan0 (A.primeBelow_isPrime L)
      (A.primeBelow_ne_bot L hp hA),
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hmap0 (A.primeBelow_isPrime L)
      (A.primeBelow_ne_bot L hp hA), map_span_natCast_eq]

p2m_export "ValuationSubring" "adicValuation_natCast_eq_exp_neg_ramificationIdx"

theorem dvd_ramificationIdx_of_valuation_pow_eq (hp : p.Prime) (hA : A.LiesOverPrime p)
    (z : L) {m a : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m)
    (hval : A.valuation (algebraMap L (AlgebraicClosure ℚ) z) ^ m =
      A.valuation (p : AlgebraicClosure ℚ) ^ a) :
    m ∣ Ideal.ramificationIdx' (Ideal.span {(p : ℤ)}) (A.primeBelow L) := by
  set e := Ideal.ramificationIdx' (Ideal.span {(p : ℤ)}) (A.primeBelow L) with he
  set w := (A.heightOneSpectrumBelow L hp hA).valuation L with hw
  have hequiv := A.isEquiv_valuation_comap_adicValuation L hp hA

  have hval' : w (z ^ m) = w ((p : L) ^ a) := by
    refine (hequiv.eq_iff).mp ?_
    simp only [Valuation.comap_apply, map_pow, map_natCast]
    exact hval
  rw [map_pow, map_pow, hw, A.adicValuation_natCast_eq_exp_neg_ramificationIdx L hp hA,
    ← he, ← WithZero.exp_nsmul] at hval'
  have hz0 : (A.heightOneSpectrumBelow L hp hA).valuation L z ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne'] at hval'
    exact WithZero.exp_ne_zero hval'.symm
  rw [← WithZero.exp_log hz0, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul, nsmul_eq_mul,
    mul_neg] at hval'

  have hdvd : (m : ℤ) ∣ (a : ℤ) * (e : ℤ) := by
    rw [← dvd_neg, ← hval']
    exact dvd_mul_right _ _
  have hdvd' : m ∣ a * e := by exact_mod_cast hdvd
  exact hcop.symm.dvd_of_dvd_mul_left hdvd'

end Ramification
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.B6Inertia"

section General

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem valuation_sub_lt_one_of_mem_inertiaSubgroupIn' (A : ValuationSubring F) {σ : F ≃ₐ[K] F}
    (hσ : σ ∈ A.inertiaSubgroupIn K) {a : F} (ha : a ∈ A) :
    σ a ∈ A ∧ A.valuation (σ a - a) < 1 := by
  obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.mp hσ
  have hdA : (d : F ≃ₐ[K] F) • A = A := d.2
  have hmem : (d : F ≃ₐ[K] F) a ∈ A := by
    have := smul_mem_pointwise_smul (d : F ≃ₐ[K] F) a A ha
    rwa [hdA] at this
  refine ⟨hmem, ?_⟩
  rw [inertiaSubgroup, MonoidHom.mem_ker] at hd
  have h := RingEquiv.congr_fun hd (IsLocalRing.residue A ⟨a, ha⟩)
  rw [MulSemiringAction.toRingAut_apply, MulSemiringAction.toRingEquiv_apply,
    ← IsLocalRing.ResidueField.residue_smul, RingAut.one_apply, IsLocalRing.residue_def,
    IsLocalRing.residue_def] at h
  have h2 : d • (⟨a, ha⟩ : A) - ⟨a, ha⟩ ∈ IsLocalRing.maximalIdeal A := Ideal.Quotient.eq.mp h
  rw [valuation_lt_one_iff] at h2
  exact h2

end General
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.B6Inertia"

section Center

variable (A : ValuationSubring (AlgebraicClosure ℚ)) {p : ℕ}

private def _root_.ValuationSubring.integralClosureToValuationSubring : integralClosure ℤ (AlgebraicClosure ℚ) →+* A :=
  (integralClosure ℤ (AlgebraicClosure ℚ)).val.toRingHom.codRestrict A.toSubring
    A.coe_integralClosure_mem

p2m_export "ValuationSubring" "integralClosureToValuationSubring"

private def _root_.ValuationSubring.center : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)) :=
  (IsLocalRing.maximalIdeal A).comap A.integralClosureToValuationSubring

p2m_export "ValuationSubring" "center"
private theorem _root_.ValuationSubring.mem_center_iff {b : integralClosure ℤ (AlgebraicClosure ℚ)} :
    b ∈ A.center ↔ A.valuation b < 1 := by
  rw [center, Ideal.mem_comap, valuation_lt_one_iff]
  rfl

p2m_export "ValuationSubring" "mem_center_iff"
scoped instance center_isPrime : A.center.IsPrime := Ideal.IsPrime.comap _

theorem natCast_mem_center (hA : A.LiesOverPrime p) :
    (p : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ A.center := by
  rw [mem_center_iff, ← mem_nonunits_iff]
  simp at hA ⊢
  exact hA

private theorem _root_.ValuationSubring.valuation_eq_one_of_notMem_center {s : integralClosure ℤ (AlgebraicClosure ℚ)}
    (hs : s ∉ A.center) : A.valuation s = 1 :=
  le_antisymm ((A.valuation_le_one_iff _).mpr (A.coe_integralClosure_mem s))
    (not_lt.mp fun h => hs (A.mem_center_iff.mpr h))

p2m_export "ValuationSubring" "valuation_eq_one_of_notMem_center"

theorem mem_primeBelow_iff_mem_center (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (x : 𝓞 L) :
    x ∈ A.primeBelow L ↔
      (⟨algebraMap L (AlgebraicClosure ℚ) (x : L), map_isIntegral_int _
        (NumberField.RingOfIntegers.isIntegral_coe x)⟩ :
          integralClosure ℤ (AlgebraicClosure ℚ)) ∈ A.center := by
  rw [mem_primeBelow_iff, mem_center_iff]

private theorem _root_.ValuationSubring.exists_integralClosure_mul_eq_of_mem (hp : p.Prime) (hA : A.LiesOverPrime p)
    (a : AlgebraicClosure ℚ) (ha : a ∈ A) :
    ∃ x s : integralClosure ℤ (AlgebraicClosure ℚ), s ∉ A.center ∧
      a * s = x := by
  let F : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {a}
  haveI : FiniteDimensional ℚ F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  let a' : F := ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
  have ha' : algebraMap F (AlgebraicClosure ℚ) a' = a := rfl
  obtain ⟨x, s, hs, hxs⟩ := A.exists_mul_eq_of_mem F hp hA a' (ha'.symm ▸ ha)
  refine ⟨⟨algebraMap F (AlgebraicClosure ℚ) (x : F), map_isIntegral_int _
      (NumberField.RingOfIntegers.isIntegral_coe x)⟩,
    ⟨algebraMap F (AlgebraicClosure ℚ) (s : F), map_isIntegral_int _
      (NumberField.RingOfIntegers.isIntegral_coe s)⟩, ?_, ?_⟩
  · rwa [← mem_primeBelow_iff_mem_center]
  · change a * algebraMap F (AlgebraicClosure ℚ) (s : F) = algebraMap F (AlgebraicClosure ℚ) (x : F)
    rw [← ha', ← map_mul, hxs]

p2m_export "ValuationSubring" "exists_integralClosure_mul_eq_of_mem"

private theorem _root_.ValuationSubring.apply_mem_and_valuation_sub_lt_one (hp : p.Prime) (hA : A.LiesOverPrime p)
    (ρ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hρ : ∀ b : integralClosure ℤ (AlgebraicClosure ℚ),
      A.valuation (ρ b - b) < 1)
    (a : AlgebraicClosure ℚ) (ha : a ∈ A) : ρ a ∈ A ∧ A.valuation (ρ a - a) < 1 := by
  obtain ⟨x, s, hs, hax⟩ := A.exists_integralClosure_mul_eq_of_mem hp hA a ha
  have hvs : A.valuation (s : AlgebraicClosure ℚ) = 1 := A.valuation_eq_one_of_notMem_center hs
  have hvx : A.valuation (x : AlgebraicClosure ℚ) ≤ 1 :=
    (A.valuation_le_one_iff _).mpr (A.coe_integralClosure_mem x)
  set c : AlgebraicClosure ℚ := ρ x - x with hc
  set c' : AlgebraicClosure ℚ := ρ s - s with hc'
  have hvc : A.valuation c < 1 := hρ x
  have hvc' : A.valuation c' < 1 := hρ s
  have hρx : ρ x = x + c := by rw [hc]; ring
  have hρs : ρ s = s + c' := by rw [hc']; ring
  have hlt : A.valuation c' < A.valuation (s : AlgebraicClosure ℚ) := by rw [hvs]; exact hvc'
  have hvρs : A.valuation (ρ s) = 1 := by
    rw [hρs, Valuation.map_add_eq_of_lt_left _ hlt, hvs]
  have hs0 : (s : AlgebraicClosure ℚ) ≠ 0 := fun h => by
    rw [h, map_zero] at hvs; exact zero_ne_one hvs
  have hρs0 : ρ s ≠ 0 := fun h => by
    rw [h, map_zero] at hvρs; exact zero_ne_one hvρs
  have hρa : ρ a = ρ x / ρ s := by
    rw [eq_div_iff hρs0, ← map_mul, hax]
  have hvρx : A.valuation (ρ x) ≤ 1 := by
    rw [hρx]
    exact Valuation.map_add_le _ hvx hvc.le
  refine ⟨?_, ?_⟩
  · rw [← A.valuation_le_one_iff, hρa, map_div₀, hvρs, div_one]
    exact hvρx
  · have ha' : a = x / s := by rw [eq_div_iff hs0, hax]
    have hdiff : ρ a - a = (c * s - x * c') / (ρ s * s) := by
      rw [hρa, ha', hρx, hρs, div_sub_div _ _ (by rw [← hρs]; exact hρs0) hs0]
      congr 1
      ring
    rw [hdiff, map_div₀, map_mul, hvρs, hvs, one_mul, div_one]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [map_mul, hvs, mul_one]; exact hvc
    · rw [map_mul]
      calc A.valuation (x : AlgebraicClosure ℚ) * A.valuation c'
          ≤ A.valuation c' := mul_le_of_le_one_left' hvx
        _ < 1 := hvc'

p2m_export "ValuationSubring" "apply_mem_and_valuation_sub_lt_one"

private theorem _root_.ValuationSubring.mem_inertiaSubgroupIn_of_forall_valuation_sub_lt_one (hp : p.Prime)
    (hA : A.LiesOverPrime p) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hσ : ∀ b : integralClosure ℤ (AlgebraicClosure ℚ), A.valuation (σ b - b) < 1) :
    σ ∈ A.inertiaSubgroupIn ℚ := by
  have key := A.apply_mem_and_valuation_sub_lt_one hp hA

  have hσinv : ∀ b : integralClosure ℤ (AlgebraicClosure ℚ), A.valuation (σ⁻¹ b - b) < 1 := by
    intro b
    have hb' : IsIntegral ℤ (σ⁻¹ (b : AlgebraicClosure ℚ)) := map_isIntegral_int _ b.2
    have h := hσ ⟨_, hb'⟩
    have e : σ (σ⁻¹ (b : AlgebraicClosure ℚ)) = b := by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    change A.valuation (σ (σ⁻¹ (b : AlgebraicClosure ℚ)) - σ⁻¹ b) < 1 at h
    rw [e] at h
    rwa [← Valuation.map_neg, neg_sub]

  have hstab : σ ∈ A.decompositionSubgroup ℚ := by
    rw [decompositionSubgroup, MulAction.mem_stabilizer_iff]
    ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
    constructor
    · intro hx
      have := (key σ hσ _ hx).1
      rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
    · intro hx
      exact (key σ⁻¹ hσinv _ hx).1

  refine Subgroup.mem_map.mpr ⟨⟨σ, hstab⟩, ?_, rfl⟩
  rw [inertiaSubgroup, MonoidHom.mem_ker]
  ext r
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  rw [MulSemiringAction.toRingAut_apply, MulSemiringAction.toRingEquiv_apply,
    ← IsLocalRing.ResidueField.residue_smul, RingAut.one_apply, IsLocalRing.residue_def,
    IsLocalRing.residue_def]
  apply Ideal.Quotient.eq.mpr
  rw [valuation_lt_one_iff]
  exact (key σ hσ a a.2).2

p2m_export "ValuationSubring" "mem_inertiaSubgroupIn_of_forall_valuation_sub_lt_one"
end Center
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.B6Inertia"

end ValuationSubring
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.B6Inertia FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.ValuationSubring"

namespace ResidueSurj

open scoped Pointwise in

theorem mem_inertiaSubgroupIn_iff_forall {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (σ : L ≃ₐ[K] L) :
    σ ∈ A.inertiaSubgroupIn K ↔
      (∀ x : L, σ.symm x ∈ A ↔ x ∈ A) ∧ ∀ a : L, a ∈ A → σ a - a ∈ A.nonunits := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hstab : (d : L ≃ₐ[K] L) • A = A := d.2
    refine ⟨fun x => ?_, fun a ha => ?_⟩
    · conv_rhs => rw [← hstab]
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      rfl
    · have hker : MulSemiringAction.toRingAut (A.decompositionSubgroup K) (IsLocalRing.ResidueField A) d = 1 := hd
      have h1 : d • IsLocalRing.residue A ⟨a, ha⟩ = IsLocalRing.residue A ⟨a, ha⟩ := by
        have := RingEquiv.congr_fun hker (IsLocalRing.residue A ⟨a, ha⟩)
        simpa using this
      rw [← IsLocalRing.ResidueField.residue_smul] at h1
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at h1
      have h2 := ValuationSubring.coe_mem_nonunits_iff.mpr h1
      simp at h2
      exact h2
  · rintro ⟨hA, hres⟩
    have hstab : σ • A = A := by
      ext x
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      exact hA x
    refine ⟨⟨σ, hstab⟩, ?_, rfl⟩
    change MulSemiringAction.toRingAut (A.decompositionSubgroup K) (IsLocalRing.ResidueField A) ⟨σ, hstab⟩ = 1
    apply RingEquiv.ext
    intro r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    change (⟨σ, hstab⟩ : A.decompositionSubgroup K) • IsLocalRing.residue A a = IsLocalRing.residue A a
    rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    apply ValuationSubring.coe_mem_nonunits_iff.mp
    have h__af := hres a a.2
    simp at h__af ⊢
    exact h__af

theorem mem_inertiaSubgroupIn_iff_of_forall_apply_eq
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K L] [Algebra E L]
    (A : ValuationSubring L) (σ : L ≃ₐ[K] L) (τ : L ≃ₐ[E] L) (h : ∀ x : L, σ x = τ x) :
    σ ∈ A.inertiaSubgroupIn K ↔ τ ∈ A.inertiaSubgroupIn E := by
  have hsymm : ∀ x : L, σ.symm x = τ.symm x := fun x => by
    apply τ.injective
    rw [← h, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  rw [mem_inertiaSubgroupIn_iff_forall, mem_inertiaSubgroupIn_iff_forall]
  simp only [hsymm, h]

end ResidueSurj
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.B6Inertia FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.ValuationSubring"

namespace DecompositionInertia

section IntegersF

variable (A : ValuationSubring (AlgebraicClosure ℚ))
  (M : Type) [Field M] [NumberField M] [Algebra M (AlgebraicClosure ℚ)]

private theorem _root_.DecompositionInertia.algebraMap_ringOfIntegers_mem (x : 𝓞 M) :
    algebraMap M (AlgebraicClosure ℚ) (x : M) ∈ A :=
  A.mem_of_isIntegral_int
    (map_isIntegral_int (algebraMap M (AlgebraicClosure ℚ))
      (NumberField.RingOfIntegers.isIntegral_coe x))

p2m_export "DecompositionInertia" "algebraMap_ringOfIntegers_mem"
private theorem _root_.DecompositionInertia.valuation_algebraMap_ringOfIntegers_le_one (x : 𝓞 M) :
    A.valuation (algebraMap M (AlgebraicClosure ℚ) (x : M)) ≤ 1 :=
  (A.valuation_le_one_iff _).mpr (algebraMap_ringOfIntegers_mem A M x)

p2m_export "DecompositionInertia" "valuation_algebraMap_ringOfIntegers_le_one"

private def _root_.DecompositionInertia.ringOfIntegersToValuationSubring : 𝓞 M →+* A :=
  ((algebraMap M (AlgebraicClosure ℚ)).comp (algebraMap (𝓞 M) M)).codRestrict A.toSubring
    (fun x => algebraMap_ringOfIntegers_mem A M x)

p2m_export "DecompositionInertia" "ringOfIntegersToValuationSubring"

def primeUnder : Ideal (𝓞 M) :=
  (IsLocalRing.maximalIdeal A).comap (ringOfIntegersToValuationSubring A M)

theorem mem_primeUnder_iff {x : 𝓞 M} :
    x ∈ primeUnder A M ↔ A.valuation (algebraMap M (AlgebraicClosure ℚ) (x : M)) < 1 := by
  rw [primeUnder, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

theorem mem_primeUnder_iff_mem_nonunits {x : 𝓞 M} :
    x ∈ primeUnder A M ↔ algebraMap M (AlgebraicClosure ℚ) (x : M) ∈ A.nonunits := by
  rw [mem_primeUnder_iff, ValuationSubring.mem_nonunits_iff]

scoped instance primeUnder_isPrime : (primeUnder A M).IsPrime :=
  Ideal.IsPrime.comap _

variable {p : ℕ}

theorem natCast_mem_primeUnder (hA : A.LiesOverPrime p) : (p : 𝓞 M) ∈ primeUnder A M := by
  rw [mem_primeUnder_iff_mem_nonunits]
  change algebraMap M (AlgebraicClosure ℚ) (algebraMap (𝓞 M) M (p : 𝓞 M)) ∈ A.nonunits
  rw [map_natCast, map_natCast]
  exact hA

theorem primeUnder_ne_bot (hp : p.Prime) (hA : A.LiesOverPrime p) : primeUnder A M ≠ ⊥ := by
  intro h
  have := natCast_mem_primeUnder A M hA
  rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at this
  exact hp.ne_zero this

theorem isMaximal_primeUnder (hp : p.Prime) (hA : A.LiesOverPrime p) :
    (primeUnder A M).IsMaximal :=
  (primeUnder_isPrime A M).isMaximal (primeUnder_ne_bot A M hp hA)

end IntegersF
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.B6Inertia FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.ValuationSubring"

section LiftF

variable (A : ValuationSubring (AlgebraicClosure ℚ))
  (F : Type) [Field F] [NumberField F] [Algebra F (AlgebraicClosure ℚ)]
  (L : IntermediateField F (AlgebraicClosure ℚ)) [FiniteDimensional F L]
  {p : ℕ}

scoped instance instNumberField_intermediateField : NumberField L := NumberField.of_module_finite F L

theorem algebraMap_restrictNormalHom_apply [Normal F L]
    (σ : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) (x : L) :
    algebraMap L (AlgebraicClosure ℚ) (AlgEquiv.restrictNormalHom L σ x) =
      σ (algebraMap L (AlgebraicClosure ℚ) x) :=
  AlgEquiv.restrictNormal_commutes σ L x

variable [IsGalois F L]

theorem exists_lift_valuation_sub_lt_one_of_mem_inertia (τ : L ≃ₐ[F] L)
    (hτ : τ ∈ (primeUnder A L).inertia (L ≃ₐ[F] L)) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ, AlgEquiv.restrictNormalHom L σ = τ ∧
      ∀ b : integralClosure ℤ (AlgebraicClosure ℚ),
        A.valuation (σ b - b) < 1 := by
  classical
  haveI : Algebra.IsAlgebraic F (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  haveI : Normal F (AlgebraicClosure ℚ) := Normal.tower_top_of_normal ℚ F _
  haveI : Algebra.IsSeparable F (AlgebraicClosure ℚ) :=
    Algebra.isSeparable_tower_top_of_isSeparable ℚ F _
  haveI : Algebra.IsAlgebraic L (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := F) L
  haveI : Algebra.IsIntegral L (AlgebraicClosure ℚ) :=
    Algebra.isAlgebraic_iff_isIntegral.mp inferInstance
  haveI : Normal L (AlgebraicClosure ℚ) := Normal.tower_top_of_normal F L _
  haveI : Algebra.IsSeparable L (AlgebraicClosure ℚ) :=
    Algebra.isSeparable_tower_top_of_isSeparable F L _
  haveI : IsGalois L (AlgebraicClosure ℚ) := ⟨⟩
  set Q : Ideal (𝓞 L) := primeUnder A L with hQdef
  set 𝔔 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)) := A.center with h𝔔def
  have hτ' : ∀ x : 𝓞 L, τ • x - x ∈ Q := fun x => (AddSubgroup.mem_inertia.mp hτ) x
  have hstabτ : τ • Q = Q := Ideal.inertia_le_stabilizer Q hτ

  letI actG : MulSemiringAction (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (integralClosure ℤ (AlgebraicClosure ℚ)) := inferInstance
  letI actGI : DistribMulAction (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) := Ideal.pointwiseDistribMulAction
  letI obj572 : MulAction (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) := DistribMulAction.toMulAction
  letI dsmulGI : DistribSMul (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) := DistribMulAction.toDistribSMul
  letI smulzGI : SMulZeroClass (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) := DistribSMul.toSMulZeroClass
  letI smulGI : SMul (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) := SMulZeroClass.toSMul

  let f : 𝓞 L →+* integralClosure ℤ (AlgebraicClosure ℚ) :=
    (algebraMap (𝓞 L) (AlgebraicClosure ℚ)).codRestrict (integralClosure ℤ (AlgebraicClosure ℚ))
      fun x => (map_isIntegral_int (algebraMap (𝓞 L) (AlgebraicClosure ℚ))
        (Algebra.IsIntegral.isIntegral x))
  letI algOB : Algebra (𝓞 L) (integralClosure ℤ (AlgebraicClosure ℚ)) := f.toAlgebra
  have hf_coe : ∀ x : 𝓞 L, ((algebraMap (𝓞 L) (integralClosure ℤ (AlgebraicClosure ℚ)) x :
      integralClosure ℤ (AlgebraicClosure ℚ)) : AlgebraicClosure ℚ) =
        algebraMap L (AlgebraicClosure ℚ) (x : L) :=
    fun x => rfl
  haveI : IsScalarTower (𝓞 L) (integralClosure ℤ (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq fun x => rfl

  have hmemQ : ∀ x : 𝓞 L, algebraMap (𝓞 L) (integralClosure ℤ (AlgebraicClosure ℚ)) x ∈ 𝔔 ↔
      x ∈ Q := fun x => by
    rw [h𝔔def, ValuationSubring.mem_center_iff, hf_coe, hQdef, mem_primeUnder_iff]
  haveI h𝔔lies : 𝔔.LiesOver Q := ⟨by
    ext x
    rw [Ideal.under_def, Ideal.mem_comap, hmemQ]⟩

  let rshF : (AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) →*
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
    { toFun := fun g => g.restrictScalars ℚ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hrshF_apply : ∀ (g : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) (x : AlgebraicClosure ℚ),
      rshF g x = g x := fun _ _ => rfl
  let rshLF : (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) →*
      (AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) :=
    { toFun := fun g => g.restrictScalars F
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let rsh : (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) →*
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := rshF.comp rshLF
  have hrsh_apply : ∀ (g : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) (x : AlgebraicClosure ℚ),
      rsh g x = g x := fun _ _ => rfl
  have hrsh_comp : ∀ g : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ, rshF (rshLF g) = rsh g :=
    fun _ => rfl

  have hres : ∀ (σ : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) (x : 𝓞 L),
      rshF σ • algebraMap (𝓞 L) (integralClosure ℤ (AlgebraicClosure ℚ)) x =
        algebraMap (𝓞 L) (integralClosure ℤ (AlgebraicClosure ℚ))
          ((AlgEquiv.restrictNormalHom L σ) • x) := by
    intro σ x
    apply Subtype.ext
    change σ (algebraMap L (AlgebraicClosure ℚ) (x : L)) =
      algebraMap L (AlgebraicClosure ℚ) ((σ.restrictNormal L) (x : L))
    exact (AlgEquiv.restrictNormal_commutes σ L (x : L)).symm

  have hresL : ∀ g : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ,
      AlgEquiv.restrictNormalHom L (rshLF g) = 1 := by
    intro g
    refine AlgEquiv.ext fun x => (algebraMap L (AlgebraicClosure ℚ)).injective ?_
    change algebraMap L (AlgebraicClosure ℚ) (((rshLF g).restrictNormal L) x) =
      algebraMap L (AlgebraicClosure ℚ) x
    rw [AlgEquiv.restrictNormal_commutes]
    exact g.commutes x
  letI actL : MulSemiringAction (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)
      (integralClosure ℤ (AlgebraicClosure ℚ)) := MulSemiringAction.compHom _ rsh
  letI actLI : DistribMulAction (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)
      (Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) := Ideal.pointwiseDistribMulAction
  letI obj573 : MulAction (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)
      (Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) := DistribMulAction.toMulAction
  letI dsmulLI : DistribSMul (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)
      (Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) := DistribMulAction.toDistribSMul
  letI smulzLI : SMulZeroClass (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)
      (Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) := DistribSMul.toSMulZeroClass
  letI smulLI : SMul (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)
      (Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) := SMulZeroClass.toSMul
  have hrs : ∀ (g : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)
      (b : integralClosure ℤ (AlgebraicClosure ℚ)), g • b = rsh g • b := fun _ _ => rfl
  have hrsI : ∀ (g : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)
      (J : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))), g • J = rsh g • J := by
    intro g J
    ext b
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv, hrs]

  haveI : SMulCommClass (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) (𝓞 L)
      (integralClosure ℤ (AlgebraicClosure ℚ)) := ⟨fun g a b => by
    apply Subtype.ext
    change g ((algebraMap L (AlgebraicClosure ℚ) (a : L)) * (b : AlgebraicClosure ℚ)) =
      algebraMap L (AlgebraicClosure ℚ) (a : L) * g (b : AlgebraicClosure ℚ)
    rw [map_mul, AlgEquiv.commutes]⟩
  letI : TopologicalSpace (integralClosure ℤ (AlgebraicClosure ℚ)) := ⊥
  haveI : DiscreteTopology (integralClosure ℤ (AlgebraicClosure ℚ)) := ⟨rfl⟩
  haveI : ContinuousSMul (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)
      (integralClosure ℤ (AlgebraicClosure ℚ)) := by
    refine continuousSMul_iff_stabilizer_isOpen.mpr fun b => ?_
    haveI : FiniteDimensional L (IntermediateField.adjoin L {(b : AlgebraicClosure ℚ)}) :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsIntegral.isIntegral (b : AlgebraicClosure ℚ))
    refine Subgroup.isOpen_mono ?_
      (IntermediateField.fixingSubgroup_isOpen
        (IntermediateField.adjoin L {(b : AlgebraicClosure ℚ)}))
    intro g hg
    rw [MulAction.mem_stabilizer_iff]
    apply Subtype.ext
    change g (b : AlgebraicClosure ℚ) = b
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    exact hg _ (IntermediateField.mem_adjoin_simple_self L (b : AlgebraicClosure ℚ))
  haveI : Algebra.IsInvariant (𝓞 L) (integralClosure ℤ (AlgebraicClosure ℚ))
      (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) := ⟨fun b hb => by
    have hb' : (b : AlgebraicClosure ℚ) ∈ Set.range (algebraMap L (AlgebraicClosure ℚ)) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro g
      exact congrArg (fun z : integralClosure ℤ (AlgebraicClosure ℚ) => (z : AlgebraicClosure ℚ))
        (hb g)
    obtain ⟨y, hy⟩ := hb'
    have hyint : IsIntegral ℤ y := by
      obtain ⟨q, hq, hq0⟩ := (b.2 : IsIntegral ℤ (b : AlgebraicClosure ℚ))
      refine ⟨q, hq, (algebraMap L (AlgebraicClosure ℚ)).injective ?_⟩
      rw [Polynomial.hom_eval₂, map_zero, hy]
      convert hq0 using 2
      rfl
    refine ⟨⟨y, hyint⟩, Subtype.ext ?_⟩
    rw [hf_coe]
    exact hy⟩

  obtain ⟨σ₀, hσ₀⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L) (E := AlgebraicClosure ℚ) τ
  have hunder : Ideal.under (𝓞 L) (rshF σ₀ • 𝔔 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) =
      Ideal.under (𝓞 L) 𝔔 := by
    ext x
    rw [Ideal.mem_under, Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, hres,
      hmemQ, hmemQ, map_inv, hσ₀]
    conv_rhs => rw [← hstabτ]
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
      (A := 𝓞 L) (G := AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)
      (rshF σ₀ • 𝔔 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) 𝔔 hunder

  set σ₁ : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ := rshLF g * σ₀ with hσ₁def
  have hσ₁G : rshF σ₁ = rsh g * rshF σ₀ := by
    rw [hσ₁def, map_mul, hrsh_comp]
  have hσ₁𝔔 : rshF σ₁ • 𝔔 = 𝔔 := by rw [hσ₁G, mul_smul, ← hrsI, ← hg]
  have hσ₁L : AlgEquiv.restrictNormalHom L σ₁ = τ := by
    rw [hσ₁def, map_mul, hresL, one_mul, hσ₀]

  have hσ₁stab : rshF σ₁ ∈
      MulAction.stabilizer (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) 𝔔 := hσ₁𝔔
  let φ₀ : (integralClosure ℤ (AlgebraicClosure ℚ) ⧸ 𝔔) ≃ₐ[ℤ ⧸ 𝔔.under ℤ]
      (integralClosure ℤ (AlgebraicClosure ℚ) ⧸ 𝔔) :=
    Ideal.Quotient.stabilizerHom 𝔔 (𝔔.under ℤ) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      ⟨rshF σ₁, hσ₁stab⟩
  have hστQ : ∀ x : 𝓞 L, Ideal.Quotient.mk 𝔔 (rshF σ₁ •
      algebraMap (𝓞 L) (integralClosure ℤ (AlgebraicClosure ℚ)) x) =
        Ideal.Quotient.mk 𝔔 (algebraMap (𝓞 L) (integralClosure ℤ (AlgebraicClosure ℚ)) x) := by
    intro x
    rw [Ideal.Quotient.eq, hres, hσ₁L, ← map_sub, hmemQ]
    exact hτ' x
  let φ : (integralClosure ℤ (AlgebraicClosure ℚ) ⧸ 𝔔) ≃ₐ[𝓞 L ⧸ Q]
      (integralClosure ℤ (AlgebraicClosure ℚ) ⧸ 𝔔) :=
    AlgEquiv.ofRingEquiv (f := (φ₀ : (integralClosure ℤ (AlgebraicClosure ℚ) ⧸ 𝔔) ≃+*
      (integralClosure ℤ (AlgebraicClosure ℚ) ⧸ 𝔔))) (by
      intro a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
      exact hστQ x)
  have hφ : ∀ b : integralClosure ℤ (AlgebraicClosure ℚ),
      φ (Ideal.Quotient.mk 𝔔 b) = Ideal.Quotient.mk 𝔔 (rshF σ₁ • b) :=
    fun b => rfl
  obtain ⟨t, ht⟩ :=
    Ideal.Quotient.stabilizerHom_surjective_of_profinite
      (G := AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) Q 𝔔 φ
  have ht' : ∀ b : integralClosure ℤ (AlgebraicClosure ℚ),
      Ideal.Quotient.mk 𝔔 ((t : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) • b) =
        Ideal.Quotient.mk 𝔔 (rshF σ₁ • b) := by
    intro b
    have h := congrArg (fun e => e (Ideal.Quotient.mk 𝔔 b)) ht
    simp only [Ideal.Quotient.stabilizerHom_apply, hφ] at h
    exact h

  have hσG : rshF ((rshLF (t : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ))⁻¹ * σ₁) =
      (rsh (t : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ))⁻¹ * rshF σ₁ := by
    rw [map_mul, map_inv, hrsh_comp]
  refine ⟨(rshLF (t : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ))⁻¹ * σ₁, ?_, ?_⟩
  · rw [map_mul, map_inv, hresL, inv_one, one_mul, hσ₁L]
  · intro b
    have h1 : rshF σ₁ • b - (t : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) • b ∈ 𝔔 := by
      rw [← Ideal.Quotient.eq]
      exact (ht' b).symm
    have h2 : ((t⁻¹ : MulAction.stabilizer (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) 𝔔) :
        AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) •
          (rshF σ₁ • b - (t : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) • b) ∈ 𝔔 := by
      have hmem := (Ideal.smul_mem_pointwise_smul_iff
        (a := ((t⁻¹ : MulAction.stabilizer (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) 𝔔) :
          AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ))).mpr h1
      rwa [MulAction.mem_stabilizer_iff.mp (t⁻¹).2] at hmem
    have h3 : ((t⁻¹ : MulAction.stabilizer (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) 𝔔) :
        AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) •
          (rshF σ₁ • b - (t : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ) • b) =
        ((rsh (t : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ))⁻¹ * rshF σ₁) • b - b := by
      rw [Subgroup.coe_inv, smul_sub, inv_smul_smul, hrs, map_inv]
      simp only [mul_smul]
    rw [h3, ← hσG] at h2
    exact A.mem_center_iff.mp h2

theorem exists_mem_inertiaSubgroupIn_restrictNormalHom_eq (hp : p.Prime) (hA : A.LiesOverPrime p)
    (τ : L ≃ₐ[F] L) (hτ : τ ∈ (primeUnder A L).inertia (L ≃ₐ[F] L)) :
    ∃ σ ∈ A.inertiaSubgroupIn F, AlgEquiv.restrictNormalHom L σ = τ := by
  obtain ⟨σ, hσL, hσ⟩ := exists_lift_valuation_sub_lt_one_of_mem_inertia A F L τ hτ
  have h1 : σ.restrictScalars ℚ ∈ A.inertiaSubgroupIn ℚ :=
    A.mem_inertiaSubgroupIn_of_forall_valuation_sub_lt_one hp hA (σ.restrictScalars ℚ) hσ
  exact ⟨σ, (ResidueSurj.mem_inertiaSubgroupIn_iff_of_forall_apply_eq A (σ.restrictScalars ℚ) σ
    (fun _ => rfl)).mp h1, hσL⟩

theorem map_restrictNormalHom_inertiaSubgroupIn_le :
    (A.inertiaSubgroupIn F).map (AlgEquiv.restrictNormalHom L) ≤
      (primeUnder A L).inertia (L ≃ₐ[F] L) := by
  rintro _ ⟨σ, hσ, rfl⟩
  refine AddSubgroup.mem_inertia.mpr fun x => ?_
  change AlgEquiv.restrictNormalHom L σ • x - x ∈ primeUnder A L
  rw [mem_primeUnder_iff]
  have hcoe : (((AlgEquiv.restrictNormalHom L σ • x - x : 𝓞 L)) : L) =
      AlgEquiv.restrictNormalHom L σ (x : L) - x := rfl
  rw [hcoe, map_sub, algebraMap_restrictNormalHom_apply]
  exact (ValuationSubring.valuation_sub_lt_one_of_mem_inertiaSubgroupIn' A hσ
    (algebraMap_ringOfIntegers_mem A L x)).2

theorem map_restrictNormalHom_inertiaSubgroupIn_eq_inertia (hp : p.Prime) (hA : A.LiesOverPrime p) :
    (A.inertiaSubgroupIn F).map (AlgEquiv.restrictNormalHom L) =
      (primeUnder A L).inertia (L ≃ₐ[F] L) := by
  refine le_antisymm (map_restrictNormalHom_inertiaSubgroupIn_le A F L) fun τ hτ => ?_
  obtain ⟨σ, hσ, rfl⟩ := exists_mem_inertiaSubgroupIn_restrictNormalHom_eq A F L hp hA τ hτ
  exact Subgroup.mem_map_of_mem _ hσ

end LiftF
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.B6Inertia FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.ValuationSubring"

theorem main
    (F : Type) [Field F] [NumberField F] [Algebra F (AlgebraicClosure ℚ)]
    (P : ValuationSubring (AlgebraicClosure ℚ)) (q : ℕ) [Fact q.Prime] (hP : P.LiesOverPrime q)
    (M : IntermediateField F (AlgebraicClosure ℚ)) [FiniteDimensional F ↥M] [IsGalois F ↥M] :
    ∃ Q : Ideal (NumberField.RingOfIntegers ↥M), Q.IsMaximal ∧
      (∀ x : NumberField.RingOfIntegers ↥M, P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) x) ≤ 1) ∧
      (∀ x : NumberField.RingOfIntegers ↥M, x ∈ Q ↔ P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) x) < 1) ∧
      (P.inertiaSubgroupIn F).map (AlgEquiv.restrictNormalHom ↥M) = Q.inertia (↥M ≃ₐ[F] ↥M) :=
  ⟨primeUnder P M, isMaximal_primeUnder P M (Fact.out : q.Prime) hP,
    fun x => valuation_algebraMap_ringOfIntegers_le_one P M x, fun _ => mem_primeUnder_iff P M,
    map_restrictNormalHom_inertiaSubgroupIn_eq_inertia P F M (Fact.out : q.Prime) hP⟩

end DecompositionInertia
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.B6Inertia FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.ValuationSubring FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.DecompositionInertia"

theorem solution
    (F : Type) [Field F] [NumberField F] [Algebra F (AlgebraicClosure ℚ)]
    (P : ValuationSubring (AlgebraicClosure ℚ)) (q : ℕ) [Fact q.Prime] (hP : P.LiesOverPrime q)
    (M : IntermediateField F (AlgebraicClosure ℚ)) [FiniteDimensional F ↥M] [IsGalois F ↥M] :
    ∃ Q : Ideal (NumberField.RingOfIntegers ↥M), Q.IsMaximal ∧
      (∀ x : NumberField.RingOfIntegers ↥M, P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) x) ≤ 1) ∧
      (∀ x : NumberField.RingOfIntegers ↥M, x ∈ Q ↔ P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) x) < 1) ∧
      (P.inertiaSubgroupIn F).map (AlgEquiv.restrictNormalHom ↥M) = Q.inertia (↥M ≃ₐ[F] ↥M) :=
  DecompositionInertia.main F P q hP M
end
end S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois
end FermatProofs
end
section

set_option autoImplicit false

theorem ValuationSubring.exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois
    (F : Type) [Field F] [NumberField F] [Algebra F (AlgebraicClosure ℚ)]
    (P : ValuationSubring (AlgebraicClosure ℚ)) (q : ℕ) [Fact q.Prime] (hP : P.LiesOverPrime q)
    (M : IntermediateField F (AlgebraicClosure ℚ)) [FiniteDimensional F ↥M] [IsGalois F ↥M] :
    ∃ Q : Ideal (NumberField.RingOfIntegers ↥M), Q.IsMaximal ∧
      (∀ x : NumberField.RingOfIntegers ↥M, P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) x) ≤ 1) ∧
      (∀ x : NumberField.RingOfIntegers ↥M, x ∈ Q ↔ P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) x) < 1) ∧
      (P.inertiaSubgroupIn F).map (AlgEquiv.restrictNormalHom ↥M) = Q.inertia (↥M ≃ₐ[F] ↥M) := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois.solution
end
section
namespace FermatProofs.S_NumberField_ramificationIdx_under_fixedField_inertia_eq_one

set_option autoImplicit false

open NumberField

namespace InertiaFieldRamificationIndex

p2m_open "Ideal NumberField.Ideal IntermediateField"

attribute [local instance] Ideal.Quotient.field

variable (F : Type) [Field F] [NumberField F]
    (M : Type) [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
    (Q : Ideal (𝓞 M)) [Q.IsMaximal]

theorem inertia_eq_top (I : Subgroup (M ≃ₐ[F] M)) (hI : I ≤ Q.inertia (M ≃ₐ[F] M)) :
    Q.inertia (M ≃ₐ[fixedField I] M) = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  rw [AddSubgroup.mem_inertia]
  intro x
  have hσ : σ.restrictScalars F ∈ fixingSubgroup (fixedField I) := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    rw [AlgEquiv.restrictScalars_apply]
    exact σ.commutes ⟨y, hy⟩
  rw [fixingSubgroup_fixedField] at hσ
  have hx := (AddSubgroup.mem_inertia.mp (hI hσ)) x
  have heq : σ • x = σ.restrictScalars F • x := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [algebraMap.smul', algebraMap.smul', AlgEquiv.smul_def, AlgEquiv.smul_def,
      AlgEquiv.restrictScalars_apply]
  rw [heq]
  exact hx

theorem ramificationIdx_under_fixedField_inertia (I : Subgroup (M ≃ₐ[F] M))
    (hI : I = Q.inertia (M ≃ₐ[F] M)) :
    (Q.under (𝓞 (fixedField I))).ramificationIdx' Q = (Q.under (𝓞 F)).ramificationIdx' Q := by
  haveI : (Q.under (𝓞 (fixedField I))).IsMaximal := Ideal.IsMaximal.under (𝓞 (fixedField I)) Q
  haveI : (Q.under (𝓞 F)).IsMaximal := Ideal.IsMaximal.under (𝓞 F) Q
  have hpE : Q.under (𝓞 (fixedField I)) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField (fixedField I))
  have hpF : Q.under (𝓞 F) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField F)
  have h1 : Nat.card (Q.inertia (M ≃ₐ[fixedField I] M)) =
      (Q.under (𝓞 (fixedField I))).ramificationIdxIn (𝓞 M) :=
    Ideal.card_inertia_eq_ramificationIdxIn (G := M ≃ₐ[fixedField I] M) (Q.under (𝓞 (fixedField I))) Q
  have h2 : (Q.under (𝓞 (fixedField I))).ramificationIdxIn (𝓞 M) =
      (Q.under (𝓞 (fixedField I))).ramificationIdx' Q :=
    (Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 (fixedField I))) Q (M ≃ₐ[fixedField I] M)).trans
      (Ideal.ramificationIdx'_eq_ramificationIdx _ Q hpE).symm
  have h3 : Q.inertia (M ≃ₐ[fixedField I] M) = ⊤ := inertia_eq_top F M Q I hI.le
  have h4 : Nat.card (Q.inertia (M ≃ₐ[fixedField I] M)) = Nat.card (M ≃ₐ[fixedField I] M) := by
    rw [h3]; exact Subgroup.card_top
  have h5 : Nat.card I = Nat.card (M ≃ₐ[fixedField I] M) :=
    Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv I).toEquiv
  have h6 : Nat.card I = (Q.under (𝓞 F)).ramificationIdxIn (𝓞 M) := by
    rw [hI]
    exact Ideal.card_inertia_eq_ramificationIdxIn (G := M ≃ₐ[F] M) (Q.under (𝓞 F)) Q
  have h7 : (Q.under (𝓞 F)).ramificationIdxIn (𝓞 M) = (Q.under (𝓞 F)).ramificationIdx' Q :=
    (Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 F)) Q (M ≃ₐ[F] M)).trans
      (Ideal.ramificationIdx'_eq_ramificationIdx _ Q hpF).symm
  omega

theorem main (E : IntermediateField F M)
    (hE : E = IntermediateField.fixedField (Q.inertia (M ≃ₐ[F] M))) :
    (Q.under (𝓞 F)).ramificationIdx' (Q.under (𝓞 ↥E)) = 1 ∧
      (Q.under (𝓞 ↥E)).ramificationIdx' Q = (Q.under (𝓞 F)).ramificationIdx' Q := by
  subst hE
  have key := ramificationIdx_under_fixedField_inertia F M Q (Q.inertia (M ≃ₐ[F] M)) rfl
  refine ⟨?_, key⟩
  haveI : (Q.under (𝓞 F)).IsMaximal := Ideal.IsMaximal.under (𝓞 F) Q
  have hpF : Q.under (𝓞 F) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField F)
  have hne : (Q.under (𝓞 F)).ramificationIdx' Q ≠ 0 :=
    IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver Q hpF
  have tower := Ideal.ramificationIdx_algebra_tower' (Q.under (𝓞 F))
    (Q.under (𝓞 ↥(IntermediateField.fixedField (Q.inertia (M ≃ₐ[F] M))))) Q
  rw [key] at tower
  exact (mul_eq_right₀ hne).mp tower.symm

end InertiaFieldRamificationIndex

theorem solution
    (F : Type) [Field F] [NumberField F]
    (M : Type) [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
    (Q : Ideal (𝓞 M)) [Q.IsMaximal]
    (E : IntermediateField F M) (hE : E = IntermediateField.fixedField (Q.inertia (M ≃ₐ[F] M))) :
    (Q.under (𝓞 F)).ramificationIdx' (Q.under (𝓞 ↥E)) = 1 ∧
      (Q.under (𝓞 ↥E)).ramificationIdx' Q = (Q.under (𝓞 F)).ramificationIdx' Q :=
  InertiaFieldRamificationIndex.main F M Q E hE
end S_NumberField_ramificationIdx_under_fixedField_inertia_eq_one
end FermatProofs
end
section

set_option autoImplicit false

open NumberField

theorem NumberField.ramificationIdx_under_fixedField_inertia_eq_one
    (F : Type) [Field F] [NumberField F]
    (M : Type) [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
    (Q : Ideal (𝓞 M)) [Q.IsMaximal]
    (E : IntermediateField F M) (hE : E = IntermediateField.fixedField (Q.inertia (M ≃ₐ[F] M))) :
    (Q.under (𝓞 F)).ramificationIdx' (Q.under (𝓞 ↥E)) = 1 ∧
      (Q.under (𝓞 ↥E)).ramificationIdx' Q = (Q.under (𝓞 F)).ramificationIdx' Q := by p2m_exact_reverting @_root_.FermatProofs.S_NumberField_ramificationIdx_under_fixedField_inertia_eq_one.solution
end
section
namespace FermatProofs.S_ValuationSubring_valuation_eq_valuation_pow_of_mem_pow_of_not_mem_pow_succ

set_option autoImplicit false

open NumberField

namespace IdealPowerValuation

p2m_open "Ideal NumberField.Ideal UniqueFactorizationMonoid"

theorem main
    (P : ValuationSubring (AlgebraicClosure ℚ))
    (M : Type) [Field M] [NumberField M] [Algebra M (AlgebraicClosure ℚ)]
    (Q : Ideal (𝓞 M)) [Q.IsMaximal]
    (hQle : ∀ x : 𝓞 M, P.valuation (algebraMap M (AlgebraicClosure ℚ) x) ≤ 1)
    (hQlt : ∀ x : 𝓞 M, x ∈ Q ↔ P.valuation (algebraMap M (AlgebraicClosure ℚ) x) < 1)
    (π : 𝓞 M) (hπ : π ∈ Q) (hπ2 : π ∉ Q ^ 2) :
    ∀ (n : ℕ) (x : 𝓞 M), x ∈ Q ^ n → x ∉ Q ^ (n + 1) →
      P.valuation (algebraMap M (AlgebraicClosure ℚ) x) =
        P.valuation (algebraMap M (AlgebraicClosure ℚ) π) ^ n := by

  set v : 𝓞 M → P.ValueGroup := fun a => P.valuation (algebraMap M (AlgebraicClosure ℚ) a) with hv
  have hvmul : ∀ a b : 𝓞 M, v (a * b) = v a * v b := by
    intro a b
    simp only [hv, RingOfIntegers.coe_eq_algebraMap, map_mul]
  have hv1 : ∀ a : 𝓞 M, a ∉ Q → v a = 1 := by
    intro a ha
    exact le_antisymm (hQle a) (not_lt.mp (mt (hQlt a).mpr ha))

  have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField M)
  have hQ0' : Q ≠ 0 := hQ0
  have hπ0 : (Ideal.span {π} : Ideal (𝓞 M)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    rintro rfl
    exact hπ2 (Submodule.zero_mem _)
  obtain ⟨J, hQJ, hfac⟩ := eq_prime_pow_mul_coprime hπ0 Q
  have hcount : Multiset.count Q (normalizedFactors (Ideal.span {π})) = 1 :=
    Ideal.count_normalizedFactors_eq
      (by rw [pow_one, Ideal.span_singleton_le_iff_mem]; exact hπ)
      (by rw [Ideal.span_singleton_le_iff_mem]; exact hπ2)
  rw [hcount, pow_one] at hfac

  have hJQ : ¬ J ≤ Q := fun h => by
    have hQJ' : Q ⊔ J = Q := sup_eq_left.mpr h
    rw [hQJ'] at hQJ
    exact (IsMaximal.ne_top ‹_›) hQJ
  obtain ⟨s, hsJ, hsQ⟩ := (SetLike.not_le_iff_exists.mp hJQ)
  have hcop : IsCoprime Q J := Ideal.isCoprime_iff_sup_eq.mpr hQJ
  intro n
  induction n with
  | zero =>
    intro x _ hx'
    rw [zero_add, pow_one] at hx'
    rw [pow_zero]
    exact hv1 x hx'
  | succ n ih =>
    intro x hx hx'

    have hxs : x * s ∈ Q * J := Ideal.mul_mem_mul (Ideal.pow_le_self n.succ_ne_zero hx) hsJ
    rw [← hfac] at hxs
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hxs
    have hzπ : z * π ∈ Q ^ (n + 1) := by
      rw [hz]
      exact Ideal.mul_mem_right s _ hx
    have hzn : z ∈ Q ^ n := by
      have h1 : Q ^ (n + 1) ∣ Ideal.span {z} * Ideal.span {π} := by
        rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_span_singleton]
        exact hzπ
      rw [hfac, pow_succ', mul_left_comm, mul_dvd_mul_iff_left hQ0'] at h1
      exact (Ideal.dvd_span_singleton).mp ((hcop.pow_left).dvd_of_dvd_mul_right h1)
    have hzn' : z ∉ Q ^ (n + 1) := by
      intro hz'
      have hxs2 : x * s ∈ Q ^ (n + 1 + 1) := by
        rw [← hz, pow_succ]
        exact Ideal.mul_mem_mul hz' hπ
      rcases Ideal.IsPrime.mem_pow_mul Q hxs2 with h | h
      · exact hx' h
      · exact hsQ h
    have hvz : v z = v π ^ n := ih z hzn hzn'
    have key : v x * v s = v z * v π := by
      rw [← hvmul, ← hvmul, hz]
    rw [hv1 s hsQ, mul_one, hvz, ← pow_succ] at key
    exact key

end IdealPowerValuation

theorem solution
    (P : ValuationSubring (AlgebraicClosure ℚ))
    (M : Type) [Field M] [NumberField M] [Algebra M (AlgebraicClosure ℚ)]
    (Q : Ideal (𝓞 M)) [Q.IsMaximal]
    (hQle : ∀ x : 𝓞 M, P.valuation (algebraMap M (AlgebraicClosure ℚ) x) ≤ 1)
    (hQlt : ∀ x : 𝓞 M, x ∈ Q ↔ P.valuation (algebraMap M (AlgebraicClosure ℚ) x) < 1)
    (π : 𝓞 M) (hπ : π ∈ Q) (hπ2 : π ∉ Q ^ 2)
    (n : ℕ) (x : 𝓞 M) (hx : x ∈ Q ^ n) (hx' : x ∉ Q ^ (n + 1)) :
    P.valuation (algebraMap M (AlgebraicClosure ℚ) x) = P.valuation (algebraMap M (AlgebraicClosure ℚ) π) ^ n :=
  IdealPowerValuation.main P M Q hQle hQlt π hπ hπ2 n x hx hx'
end S_ValuationSubring_valuation_eq_valuation_pow_of_mem_pow_of_not_mem_pow_succ
end FermatProofs
end
section

set_option autoImplicit false

open NumberField

theorem ValuationSubring.valuation_eq_valuation_pow_of_mem_pow_of_not_mem_pow_succ
    (P : ValuationSubring (AlgebraicClosure ℚ))
    (M : Type) [Field M] [NumberField M] [Algebra M (AlgebraicClosure ℚ)]
    (Q : Ideal (𝓞 M)) [Q.IsMaximal]
    (hQle : ∀ x : 𝓞 M, P.valuation (algebraMap M (AlgebraicClosure ℚ) x) ≤ 1)
    (hQlt : ∀ x : 𝓞 M, x ∈ Q ↔ P.valuation (algebraMap M (AlgebraicClosure ℚ) x) < 1)
    (π : 𝓞 M) (hπ : π ∈ Q) (hπ2 : π ∉ Q ^ 2)
    (n : ℕ) (x : 𝓞 M) (hx : x ∈ Q ^ n) (hx' : x ∉ Q ^ (n + 1)) :
    P.valuation (algebraMap M (AlgebraicClosure ℚ) x) = P.valuation (algebraMap M (AlgebraicClosure ℚ) π) ^ n := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_valuation_eq_valuation_pow_of_mem_pow_of_not_mem_pow_succ.solution
end
section
namespace FermatProofs.S_ValuationSubring_exists_valuation_mul_zpow_eq_one_of_forall_inertia_apply_eq

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000

open NumberField

namespace InertiaFixedValuation

section dedekind
variable {A : Type*} [CommRing A] [IsDedekindDomain A]

theorem le_pow_iff_le_count [DecidableEq (Ideal A)] {x p : Ideal A} (hx : x ≠ ⊥) (hp : p.IsPrime) (hp0 : p ≠ ⊥) (n : ℕ) :
    x ≤ p ^ n ↔ n ≤ (UniqueFactorizationMonoid.normalizedFactors x).count p := by
  rw [← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors (Ideal.prime_of_isPrime hp0 hp).irreducible hx,
    normalize_eq]
  exact_mod_cast Iff.rfl

theorem exists_mem_pow_not_mem_pow_succ {p : Ideal A} (hp : p.IsPrime) (hp0 : p ≠ ⊥) {x : A} (hx : x ≠ 0) :
    ∃ n : ℕ, x ∈ p ^ n ∧ x ∉ p ^ (n + 1) := by
  classical
  refine ⟨(UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})).count p, ?_, ?_⟩
  · rw [← Ideal.span_singleton_le_iff_mem, le_pow_iff_le_count (by simpa using hx) hp hp0]
  · rw [← Ideal.span_singleton_le_iff_mem, le_pow_iff_le_count (by simpa using hx) hp hp0]; omega

theorem exists_mem_not_mem_sq {p : Ideal A} (hp : p.IsPrime) (hp0 : p ≠ ⊥) : ∃ π ∈ p, π ∉ p ^ 2 := by
  have h := Ideal.pow_succ_lt_pow hp0 1
  rw [pow_one] at h
  obtain ⟨π, hπ, hπ2⟩ := SetLike.exists_of_lt h
  exact ⟨π, hπ, hπ2⟩

end dedekind

section transport
variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]

theorem algebraMap_mem_pow_ramificationIdx_mul (Q : Ideal B) (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥)
    (hmap0 : (Q.under A).map (algebraMap A B) ≠ ⊥)
    (a : A) (m : ℕ) (ha : a ∈ Q.under A ^ m) (ha' : a ∉ Q.under A ^ (m + 1)) :
    algebraMap A B a ∈ Q ^ ((Q.under A).ramificationIdx' Q * m) ∧
      algebraMap A B a ∉ Q ^ ((Q.under A).ramificationIdx' Q * m + 1) := by
  classical
  set 𝔮 := Q.under A with h𝔮
  set e := 𝔮.ramificationIdx' Q with he
  have h𝔮p : 𝔮.IsPrime := hQ.under A

  obtain ⟨I, hI⟩ : 𝔮 ^ m ∣ Ideal.span {a} := (Ideal.dvd_iff_le).mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have hI𝔮 : ¬ I ≤ 𝔮 := by
    intro hle
    apply ha'
    rw [← Ideal.span_singleton_le_iff_mem, hI, pow_succ]
    exact Ideal.mul_mono_right hle
  have hmapI : ¬ I.map (algebraMap A B) ≤ Q := by
    rwa [Ideal.map_le_iff_le_comap]

  have hle : 𝔮.map (algebraMap A B) ≤ Q ^ e := Ideal.le_pow_ramificationIdx
  have hcount : (UniqueFactorizationMonoid.normalizedFactors (𝔮.map (algebraMap A B))).count Q = e :=
    (Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hmap0 hQ hQ0).symm
  have hpowle : (𝔮.map (algebraMap A B)) ^ m ≤ Q ^ (e * m) := by
    rw [pow_mul]; exact Ideal.pow_right_mono hle m
  have hpownle : ¬ (𝔮.map (algebraMap A B)) ^ m ≤ Q ^ (e * m + 1) := by
    rw [le_pow_iff_le_count (pow_ne_zero m hmap0) hQ hQ0, UniqueFactorizationMonoid.normalizedFactors_pow,
      Multiset.count_nsmul, hcount, mul_comm m e]
    omega
  have hspan : Ideal.span {algebraMap A B a} = (𝔮.map (algebraMap A B)) ^ m * I.map (algebraMap A B) := by
    rw [← Ideal.map_pow, ← Ideal.map_mul, ← hI, Ideal.map_span, Set.image_singleton]
  constructor
  · rw [← Ideal.span_singleton_le_iff_mem, hspan]
    exact Ideal.mul_le_left.trans hpowle
  · rw [← Ideal.span_singleton_le_iff_mem, hspan, ← Ideal.dvd_iff_le]
    intro hdvd
    have hQprime : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
    have hndvd : ¬ Q ∣ I.map (algebraMap A B) := by rwa [Ideal.dvd_iff_le]
    have := hQprime.pow_dvd_of_dvd_mul_right (e * m + 1) hndvd hdvd
    exact hpownle (Ideal.dvd_iff_le.mp this)

end transport

theorem exists_valuation_eq_zpow (P : ValuationSubring (AlgebraicClosure ℚ))
    (M : Type) [Field M] [NumberField M] [Algebra M (AlgebraicClosure ℚ)]
    (Q : Ideal (𝓞 M)) [hQm : Q.IsMaximal] (hQ0 : Q ≠ ⊥)
    (hQle : ∀ x : 𝓞 M, P.valuation (algebraMap M (AlgebraicClosure ℚ) x) ≤ 1)
    (hQlt : ∀ x : 𝓞 M, x ∈ Q ↔ P.valuation (algebraMap M (AlgebraicClosure ℚ) x) < 1)
    (π : 𝓞 M) (hπ : π ∈ Q) (hπ2 : π ∉ Q ^ 2) (z : M) (hz : z ≠ 0) :
    ∃ k : ℤ, P.valuation (algebraMap M (AlgebraicClosure ℚ) z) = P.valuation (algebraMap M (AlgebraicClosure ℚ) π) ^ k := by

  obtain ⟨⟨a, b'⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 M)) (S := M) z
  set b : 𝓞 M := (b' : 𝓞 M) with hbdef
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero b'.2
  have hbM0 : algebraMap (𝓞 M) M b ≠ 0 := fun h => hb0 ((IsFractionRing.injective (𝓞 M) M) (by rw [h, map_zero]))
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hz
    have : z * algebraMap (𝓞 M) M b = 0 := by simpa using hab
    exact (mul_eq_zero.mp this).resolve_right hbM0
  obtain ⟨na, hna, hna'⟩ := exists_mem_pow_not_mem_pow_succ hQm.isPrime hQ0 ha0
  obtain ⟨nb, hnb, hnb'⟩ := exists_mem_pow_not_mem_pow_succ hQm.isPrime hQ0 hb0
  have hva := ValuationSubring.valuation_eq_valuation_pow_of_mem_pow_of_not_mem_pow_succ P M Q hQle hQlt π hπ hπ2 na a hna hna'
  have hvb := ValuationSubring.valuation_eq_valuation_pow_of_mem_pow_of_not_mem_pow_succ P M Q hQle hQlt π hπ hπ2 nb b hnb hnb'
  have hπv0 : P.valuation (algebraMap M (AlgebraicClosure ℚ) π) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap M (AlgebraicClosure ℚ)).injective]
    intro h
    apply hπ2
    have : π = 0 := by exact_mod_cast h
    simp [this]
  refine ⟨(na : ℤ) - (nb : ℤ), ?_⟩
  have hz' : algebraMap M (AlgebraicClosure ℚ) z =
      algebraMap M (AlgebraicClosure ℚ) a / algebraMap M (AlgebraicClosure ℚ) b := by
    rw [eq_div_iff ((map_ne_zero_iff _ (algebraMap M (AlgebraicClosure ℚ)).injective).mpr hbM0), ← map_mul]
    congr 1
  rw [hz', map_div₀, hva, hvb, zpow_sub₀ hπv0, zpow_natCast, zpow_natCast]

section InertiaFieldValuation

set_option maxHeartbeats 6400000 in
theorem main
    (F : Type) [Field F] [NumberField F] [Algebra F (AlgebraicClosure ℚ)]
    (P : ValuationSubring (AlgebraicClosure ℚ)) (q : ℕ) [Fact q.Prime] (hP : P.LiesOverPrime q)
    (ϖ : F) (hϖP : algebraMap F (AlgebraicClosure ℚ) ϖ ∈ P)
    (hirr : Irreducible (⟨ϖ, hϖP⟩ : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ)))))
    (M : IntermediateField F (AlgebraicClosure ℚ)) [FiniteDimensional F ↥M] [IsGalois F ↥M]
    (Q : Ideal (NumberField.RingOfIntegers ↥M)) [hQm : Q.IsMaximal]
    (hQle : ∀ x : NumberField.RingOfIntegers ↥M, P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) x) ≤ 1)
    (hQlt : ∀ x : NumberField.RingOfIntegers ↥M, x ∈ Q ↔ P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) x) < 1)
    (y : ↥M) (hy : y ≠ 0)
    (hfix : ∀ τ : ↥M ≃ₐ[F] ↥M, τ ∈ Q.inertia (↥M ≃ₐ[F] ↥M) → τ y = y) :
    ∃ n : ℤ, P.valuation (((y : AlgebraicClosure ℚ)) * (algebraMap F (AlgebraicClosure ℚ) ϖ) ^ n) = 1 := by
  classical

  haveI : IsScalarTower ℚ F ↥M := IsScalarTower.of_algebraMap_eq fun r => by rw [eq_ratCast, eq_ratCast, map_ratCast]
  haveI : CharZero ↥M := charZero_of_injective_algebraMap (algebraMap F ↥M).injective
  haveI : FiniteDimensional ℚ ↥M := Module.Finite.trans F ↥M
  haveI hNF : NumberField ↥M := @NumberField.mk _ _ inferInstance inferInstance

  set E : IntermediateField F ↥M := IntermediateField.fixedField (Q.inertia (↥M ≃ₐ[F] ↥M)) with hE
  have hyE : y ∈ E := (IntermediateField.mem_fixedField_iff _ _).mpr hfix
  haveI : IsScalarTower ℚ F ↥E := IsScalarTower.of_algebraMap_eq fun r => by rw [eq_ratCast, eq_ratCast, map_ratCast]
  haveI : CharZero ↥E := charZero_of_injective_algebraMap (algebraMap F ↥E).injective
  haveI : FiniteDimensional F ↥E := IntermediateField.finiteDimensional_left E
  haveI : FiniteDimensional ℚ ↥E := Module.Finite.trans F ↥E
  haveI hNE : NumberField ↥E := @NumberField.mk _ _ inferInstance inferInstance

  obtain ⟨-, hee⟩ := NumberField.ramificationIdx_under_fixedField_inertia_eq_one F ↥M Q E hE
  set e := (Q.under (𝓞 F)).ramificationIdx' Q with hedef

  have hqv : P.valuation ((q : ℕ) : AlgebraicClosure ℚ) < 1 := (ValuationSubring.mem_nonunits_iff P).mp hP
  have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQm (NumberField.RingOfIntegers.not_isField ↥M)
  have hqQ : ((q : ℕ) : 𝓞 ↥M) ∈ Q := by
    rw [hQlt]; simpa using hqv
  have hq0M : ((q : ℕ) : 𝓞 ↥M) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hmapF0 : (Q.under (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 ↥M)) ≠ ⊥ := by
    intro h
    have : algebraMap (𝓞 F) (𝓞 ↥M) (q : ℕ) ∈ (Q.under (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 ↥M)) :=
      Ideal.mem_map_of_mem _ (by rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hqQ)
    rw [h, Ideal.mem_bot, map_natCast] at this
    exact hq0M this
  have hmapE0 : (Q.under (𝓞 ↥E)).map (algebraMap (𝓞 ↥E) (𝓞 ↥M)) ≠ ⊥ := by
    intro h
    have : algebraMap (𝓞 ↥E) (𝓞 ↥M) (q : ℕ) ∈ (Q.under (𝓞 ↥E)).map (algebraMap (𝓞 ↥E) (𝓞 ↥M)) :=
      Ideal.mem_map_of_mem _ (by rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hqQ)
    rw [h, Ideal.mem_bot, map_natCast] at this
    exact hq0M this
  have h𝔭0 : Q.under (𝓞 F) ≠ ⊥ := fun h => hmapF0 (by rw [h, Ideal.map_bot])
  have hQE0 : Q.under (𝓞 ↥E) ≠ ⊥ := fun h => hmapE0 (by rw [h, Ideal.map_bot])

  obtain ⟨πM, hπM, hπM2⟩ := exists_mem_not_mem_sq hQm.isPrime hQ0
  set V := P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) πM) with hVdef
  have hV0 : V ≠ 0 := by
    rw [hVdef, Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap ↥M (AlgebraicClosure ℚ)).injective]
    intro h
    apply hπM2
    have : πM = 0 := by exact_mod_cast h
    simp [this]
  have hVlt : V < 1 := by rw [hVdef, ← hQlt]; exact hπM
  have hQle' : (Q.under (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 ↥M)) ≤ Q := Ideal.map_comap_le
  have he0 : e ≠ 0 := by
    rw [hedef]
    exact Ideal.IsDedekindDomain.ramificationIdx_ne_zero hmapF0 hQm.isPrime hQle'
  set W := V ^ e with hWdef
  have hW0 : W ≠ 0 := pow_ne_zero e hV0
  have hWlt : W < 1 := pow_lt_one₀ zero_le' hVlt he0
  have hWpos : 0 < W := lt_of_le_of_ne zero_le' hW0.symm

  have hreadF : ∀ (c : 𝓞 F) (m : ℕ), c ∈ Q.under (𝓞 F) ^ m → c ∉ Q.under (𝓞 F) ^ (m + 1) →
      P.valuation (algebraMap F (AlgebraicClosure ℚ) c) = W ^ m := by
    intro c m hm hm'
    obtain ⟨h1, h2⟩ := algebraMap_mem_pow_ramificationIdx_mul Q hQm.isPrime hQ0 hmapF0 c m hm hm'
    have := ValuationSubring.valuation_eq_valuation_pow_of_mem_pow_of_not_mem_pow_succ P ↥M Q hQle hQlt πM hπM hπM2
      _ _ h1 h2
    rw [← hedef] at this
    rw [hWdef, ← pow_mul, ← this]
    congr 1
  have hreadE : ∀ (c : 𝓞 ↥E) (m : ℕ), c ∈ Q.under (𝓞 ↥E) ^ m → c ∉ Q.under (𝓞 ↥E) ^ (m + 1) →
      P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) ((c : ↥E) : ↥M)) = W ^ m := by
    intro c m hm hm'
    obtain ⟨h1, h2⟩ := algebraMap_mem_pow_ramificationIdx_mul Q hQm.isPrime hQ0 hmapE0 c m hm hm'
    rw [hee] at h1 h2
    have := ValuationSubring.valuation_eq_valuation_pow_of_mem_pow_of_not_mem_pow_succ P ↥M Q hQle hQlt πM hπM hπM2
      _ _ h1 h2
    rw [hWdef, ← pow_mul, ← this]
    congr 1

  have hfracF : ∀ z : F, z ≠ 0 → ∃ k : ℤ, P.valuation (algebraMap F (AlgebraicClosure ℚ) z) = W ^ k := by
    intro z hz
    obtain ⟨⟨a, b'⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 F)) (S := F) z
    set b : 𝓞 F := (b' : 𝓞 F) with hbdef
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero b'.2
    have hbF0 : algebraMap (𝓞 F) F b ≠ 0 := fun h => hb0 ((IsFractionRing.injective (𝓞 F) F) (by rw [h, map_zero]))
    have ha0 : a ≠ 0 := by
      rintro rfl; apply hz
      have : z * algebraMap (𝓞 F) F b = 0 := by simpa using hab
      exact (mul_eq_zero.mp this).resolve_right hbF0
    obtain ⟨na, hna, hna'⟩ := exists_mem_pow_not_mem_pow_succ ((hQm.isPrime).under (𝓞 F)) h𝔭0 ha0
    obtain ⟨nb, hnb, hnb'⟩ := exists_mem_pow_not_mem_pow_succ ((hQm.isPrime).under (𝓞 F)) h𝔭0 hb0
    have hva := hreadF a na hna hna'
    have hvb := hreadF b nb hnb hnb'
    refine ⟨(na : ℤ) - (nb : ℤ), ?_⟩
    have hz' : algebraMap F (AlgebraicClosure ℚ) z =
        algebraMap F (AlgebraicClosure ℚ) a / algebraMap F (AlgebraicClosure ℚ) b := by
      rw [eq_div_iff ((map_ne_zero_iff _ (algebraMap F (AlgebraicClosure ℚ)).injective).mpr hbF0), ← map_mul]
      congr 1
    rw [hz', map_div₀, hva, hvb, zpow_sub₀ hW0, zpow_natCast, zpow_natCast]
  have hfracE : ∀ z : ↥E, z ≠ 0 → ∃ k : ℤ, P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) (z : ↥M)) = W ^ k := by
    intro z hz
    obtain ⟨⟨a, b'⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 ↥E)) (S := ↥E) z
    set b : 𝓞 ↥E := (b' : 𝓞 ↥E) with hbdef
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero b'.2
    have hbE0 : algebraMap (𝓞 ↥E) ↥E b ≠ 0 := fun h => hb0 ((IsFractionRing.injective (𝓞 ↥E) ↥E) (by rw [h, map_zero]))
    have ha0 : a ≠ 0 := by
      rintro rfl; apply hz
      have : z * algebraMap (𝓞 ↥E) ↥E b = 0 := by simpa using hab
      exact (mul_eq_zero.mp this).resolve_right hbE0
    obtain ⟨na, hna, hna'⟩ := exists_mem_pow_not_mem_pow_succ ((hQm.isPrime).under (𝓞 ↥E)) hQE0 ha0
    obtain ⟨nb, hnb, hnb'⟩ := exists_mem_pow_not_mem_pow_succ ((hQm.isPrime).under (𝓞 ↥E)) hQE0 hb0
    have hva := hreadE a na hna hna'
    have hvb := hreadE b nb hnb hnb'
    refine ⟨(na : ℤ) - (nb : ℤ), ?_⟩
    have hbM0 : algebraMap ↥M (AlgebraicClosure ℚ) ((b : ↥E) : ↥M) ≠ 0 := by
      rw [map_ne_zero_iff _ (algebraMap ↥M (AlgebraicClosure ℚ)).injective]
      intro h
      apply hbE0
      have : (b : ↥E) = 0 := by exact_mod_cast h
      simpa using this
    have hz' : algebraMap ↥M (AlgebraicClosure ℚ) (z : ↥M) =
        algebraMap ↥M (AlgebraicClosure ℚ) ((a : ↥E) : ↥M) / algebraMap ↥M (AlgebraicClosure ℚ) ((b : ↥E) : ↥M) := by
      rw [eq_div_iff hbM0, ← map_mul]
      congr 1
      have := congrArg (fun w : ↥E => (w : ↥M)) hab
      simpa using this
    rw [hz', map_div₀, hva, hvb, zpow_sub₀ hW0, zpow_natCast, zpow_natCast]

  have hunit : ∀ x : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ))), IsUnit x → P.valuation (algebraMap F (AlgebraicClosure ℚ) (x : F)) = 1 := by
    intro x hx
    obtain ⟨w, hw⟩ := hx.exists_right_inv
    have h1 : P.valuation (algebraMap F (AlgebraicClosure ℚ) ((x * w : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ)))) : F)) = 1 := by
      rw [hw, show ((1 : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ)))) : F) = 1 from rfl, map_one, map_one]
    have hxle : P.valuation (algebraMap F (AlgebraicClosure ℚ) (x : F)) ≤ 1 := (P.valuation_le_one_iff _).mpr x.2
    have hwle : P.valuation (algebraMap F (AlgebraicClosure ℚ) (w : F)) ≤ 1 := (P.valuation_le_one_iff _).mpr w.2
    rw [show ((x * w : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ)))) : F) = (x : F) * (w : F) from rfl, map_mul, map_mul] at h1
    refine le_antisymm hxle (not_lt.mp fun hlt => ?_)
    have : P.valuation (algebraMap F (AlgebraicClosure ℚ) (x : F)) *
        P.valuation (algebraMap F (AlgebraicClosure ℚ) (w : F)) < 1 :=
      calc _ ≤ P.valuation (algebraMap F (AlgebraicClosure ℚ) (x : F)) * 1 := by gcongr
        _ < 1 := by rwa [mul_one]
    exact absurd h1 this.ne

  have hϖ0 : ϖ ≠ 0 := fun h => hirr.ne_zero (Subtype.ext h)
  have hvϖlt : P.valuation (algebraMap F (AlgebraicClosure ℚ) ϖ) < 1 := by
    have hle : P.valuation (algebraMap F (AlgebraicClosure ℚ) ϖ) ≤ 1 := (P.valuation_le_one_iff _).mpr hϖP
    refine lt_of_le_of_ne hle fun heq => hirr.not_isUnit ?_
    have hinvP : algebraMap F (AlgebraicClosure ℚ) ϖ⁻¹ ∈ P := by
      rw [← P.valuation_le_one_iff, map_inv₀, map_inv₀, heq, inv_one]
    exact ⟨⟨⟨ϖ, hϖP⟩, ⟨ϖ⁻¹, hinvP⟩, Subtype.ext (mul_inv_cancel₀ hϖ0), Subtype.ext (inv_mul_cancel₀ hϖ0)⟩, rfl⟩
  obtain ⟨πF, hπF, hπF2⟩ := exists_mem_not_mem_sq ((hQm.isPrime).under (𝓞 F)) h𝔭0
  have hvπF : P.valuation (algebraMap F (AlgebraicClosure ℚ) πF) = W := by
    simpa using hreadF πF 1 (by simpa using hπF) (by simpa using hπF2)
  have hπF0 : (πF : F) ≠ 0 := by
    intro h
    have : P.valuation (algebraMap F (AlgebraicClosure ℚ) πF) = 0 := by rw [h, map_zero, map_zero]
    exact hW0 (hvπF ▸ this)
  obtain ⟨k, hk⟩ := hfracF ϖ hϖ0
  have hk1 : k = 1 := by

    have hk1' : 1 ≤ k := by
      by_contra h
      have hk0 : k ≤ 0 := by omega
      have h1le : 1 ≤ W ^ k := by
        obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
        rw [hn, zpow_neg, zpow_natCast, one_le_inv₀ (pow_pos hWpos n)]
        exact pow_le_one₀ zero_le' hWlt.le
      exact absurd (hk ▸ hvϖlt) (not_lt.mpr h1le)
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    set n : ℕ := (k - 1).toNat with hndef
    have hn : (n : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    have hn1 : n ≠ 0 := by omega

    have hvp : P.valuation (algebraMap F (AlgebraicClosure ℚ) ((πF : F) ^ n)) = W ^ n := by
      rw [map_pow, map_pow, hvπF]
    have hvt : P.valuation (algebraMap F (AlgebraicClosure ℚ) (ϖ / (πF : F) ^ n)) = W := by
      rw [map_div₀, map_div₀, hk, hvp, ← zpow_natCast, hn, ← zpow_sub₀ hW0]
      simp
    have htP : algebraMap F (AlgebraicClosure ℚ) (ϖ / (πF : F) ^ n) ∈ P :=
      (P.valuation_le_one_iff _).mp (hvt.le.trans hWlt.le)
    have hpP : algebraMap F (AlgebraicClosure ℚ) ((πF : F) ^ n) ∈ P :=
      (P.valuation_le_one_iff _).mp (hvp.le.trans (pow_le_one₀ zero_le' hWlt.le))
    have hprod : (⟨ϖ, hϖP⟩ : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ)))) =
        (⟨ϖ / (πF : F) ^ n, htP⟩ : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ)))) * ⟨(πF : F) ^ n, hpP⟩ := by
      apply Subtype.ext
      show ϖ = ϖ / (πF : F) ^ n * (πF : F) ^ n
      rw [div_mul_cancel₀ _ (pow_ne_zero n hπF0)]
    rcases hirr.isUnit_or_isUnit hprod with hu | hu
    · have := hunit _ hu
      change P.valuation (algebraMap F (AlgebraicClosure ℚ) (ϖ / (πF : F) ^ n)) = 1 at this
      rw [hvt] at this
      exact hWlt.ne this
    · have := hunit _ hu
      change P.valuation (algebraMap F (AlgebraicClosure ℚ) ((πF : F) ^ n)) = 1 at this
      rw [hvp] at this
      exact (pow_lt_one₀ zero_le' hWlt hn1).ne this
  have hvϖW : P.valuation (algebraMap F (AlgebraicClosure ℚ) ϖ) = W := by rw [hk, hk1, zpow_one]

  have hyE0 : (⟨y, hyE⟩ : ↥E) ≠ 0 := fun h => hy (congrArg Subtype.val h)
  obtain ⟨j, hj⟩ := hfracE ⟨y, hyE⟩ hyE0
  refine ⟨-j, ?_⟩
  rw [map_mul, map_zpow₀, hvϖW, show ((y : AlgebraicClosure ℚ)) = algebraMap ↥M (AlgebraicClosure ℚ) y from rfl,
    show (y : ↥M) = ((⟨y, hyE⟩ : ↥E) : ↥M) from rfl, hj, ← zpow_add₀ hW0, add_neg_cancel, zpow_zero]

end InertiaFieldValuation

end InertiaFixedValuation

theorem solution
    (F : Type) [Field F] [NumberField F] [Algebra F (AlgebraicClosure ℚ)]
    (P : ValuationSubring (AlgebraicClosure ℚ)) (q : ℕ) [Fact q.Prime] (hP : P.LiesOverPrime q)
    (ϖ : F) (hϖP : algebraMap F (AlgebraicClosure ℚ) ϖ ∈ P)
    (hirr : Irreducible (⟨ϖ, hϖP⟩ : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ)))))
    (M : IntermediateField F (AlgebraicClosure ℚ)) [FiniteDimensional F ↥M] [IsGalois F ↥M]
    (Q : Ideal (NumberField.RingOfIntegers ↥M)) [Q.IsMaximal]
    (hQle : ∀ x : NumberField.RingOfIntegers ↥M, P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) x) ≤ 1)
    (hQlt : ∀ x : NumberField.RingOfIntegers ↥M, x ∈ Q ↔ P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) x) < 1)
    (y : ↥M) (hy : y ≠ 0)
    (hfix : ∀ τ : ↥M ≃ₐ[F] ↥M, τ ∈ Q.inertia (↥M ≃ₐ[F] ↥M) → τ y = y) :
    ∃ n : ℤ, P.valuation (((y : AlgebraicClosure ℚ)) * (algebraMap F (AlgebraicClosure ℚ) ϖ) ^ n) = 1 :=
  InertiaFixedValuation.main F P q hP ϖ hϖP hirr M Q hQle hQlt y hy hfix
end S_ValuationSubring_exists_valuation_mul_zpow_eq_one_of_forall_inertia_apply_eq
end FermatProofs
end
section

set_option autoImplicit false

theorem ValuationSubring.exists_valuation_mul_zpow_eq_one_of_forall_inertia_apply_eq
    (F : Type) [Field F] [NumberField F] [Algebra F (AlgebraicClosure ℚ)]
    (P : ValuationSubring (AlgebraicClosure ℚ)) (q : ℕ) [Fact q.Prime] (hP : P.LiesOverPrime q)
    (ϖ : F) (hϖP : algebraMap F (AlgebraicClosure ℚ) ϖ ∈ P)
    (hirr : Irreducible (⟨ϖ, hϖP⟩ : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ)))))
    (M : IntermediateField F (AlgebraicClosure ℚ)) [FiniteDimensional F ↥M] [IsGalois F ↥M]
    (Q : Ideal (NumberField.RingOfIntegers ↥M)) [Q.IsMaximal]
    (hQle : ∀ x : NumberField.RingOfIntegers ↥M, P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) x) ≤ 1)
    (hQlt : ∀ x : NumberField.RingOfIntegers ↥M, x ∈ Q ↔ P.valuation (algebraMap ↥M (AlgebraicClosure ℚ) x) < 1)
    (y : ↥M) (hy : y ≠ 0)
    (hfix : ∀ τ : ↥M ≃ₐ[F] ↥M, τ ∈ Q.inertia (↥M ≃ₐ[F] ↥M) → τ y = y) :
    ∃ n : ℤ, P.valuation (((y : AlgebraicClosure ℚ)) * (algebraMap F (AlgebraicClosure ℚ) ϖ) ^ n) = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_exists_valuation_mul_zpow_eq_one_of_forall_inertia_apply_eq.solution
end
section
namespace FermatProofs.S_ValuationSubring_isDiscreteValuationRing_comap_fixedField_inertiaSubgroupIn_of_irreducible

set_option autoImplicit false

namespace InertiaFieldDiscreteValuation

open ValuationSubring

variable (F : Type) [Field F] [NumberField F] [Algebra F (AlgebraicClosure ℚ)]
  (P : ValuationSubring (AlgebraicClosure ℚ)) (q : ℕ) [Fact q.Prime]

theorem val_varpi_lt_one (ϖ : F) (hϖP : algebraMap F (AlgebraicClosure ℚ) ϖ ∈ P)
    (hirr : Irreducible (⟨ϖ, hϖP⟩ : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ))))) :
    P.valuation (algebraMap F (AlgebraicClosure ℚ) ϖ) < 1 := by
  have hle : P.valuation (algebraMap F (AlgebraicClosure ℚ) ϖ) ≤ 1 := (P.valuation_le_one_iff _).mpr hϖP
  refine lt_of_le_of_ne hle fun heq => hirr.not_isUnit ?_
  have hϖ0 : ϖ ≠ 0 := fun h => hirr.ne_zero (Subtype.ext h)
  have hinvP : algebraMap F (AlgebraicClosure ℚ) ϖ⁻¹ ∈ P := by
    rw [← P.valuation_le_one_iff, map_inv₀, map_inv₀, heq, inv_one]
  exact ⟨⟨⟨ϖ, hϖP⟩, ⟨ϖ⁻¹, hinvP⟩, Subtype.ext (mul_inv_cancel₀ hϖ0), Subtype.ext (inv_mul_cancel₀ hϖ0)⟩, rfl⟩

theorem key (hP : P.LiesOverPrime q) (ϖ : F) (hϖP : algebraMap F (AlgebraicClosure ℚ) ϖ ∈ P)
    (hirr : Irreducible (⟨ϖ, hϖP⟩ : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ)))))
    (y : AlgebraicClosure ℚ) (hy0 : y ≠ 0) (hyP : y ∈ P)
    (hfix : ∀ σ ∈ P.inertiaSubgroupIn F, σ y = y) :
    ∃ (m : ℕ) (u : AlgebraicClosure ℚ), P.valuation u = 1 ∧ (∀ σ ∈ P.inertiaSubgroupIn F, σ u = u) ∧
      y = u * (algebraMap F (AlgebraicClosure ℚ) ϖ) ^ m := by
  classical

  haveI : IsScalarTower ℚ F (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq fun r => by rw [eq_ratCast, eq_ratCast, map_ratCast]
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  haveI : Algebra.IsAlgebraic F (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  haveI : IsAlgClosure F (AlgebraicClosure ℚ) := ⟨inferInstance, inferInstance⟩
  haveI : Normal F (AlgebraicClosure ℚ) := inferInstance
  let K₁ : IntermediateField F (AlgebraicClosure ℚ) := IntermediateField.adjoin F {y}
  haveI : FiniteDimensional F ↥K₁ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  haveI : FiniteDimensional F ↥(IntermediateField.normalClosure F ↥K₁ (AlgebraicClosure ℚ)) := inferInstance
  haveI : IsGalois F ↥(IntermediateField.normalClosure F ↥K₁ (AlgebraicClosure ℚ)) := by
    rw [isGalois_iff]; exact ⟨inferInstance, inferInstance⟩
  have hyM : y ∈ IntermediateField.normalClosure F ↥K₁ (AlgebraicClosure ℚ) := IntermediateField.le_normalClosure K₁ (IntermediateField.mem_adjoin_simple_self F y)
  obtain ⟨Q, hQmax, hQle, hQlt, hQI⟩ :=
    ValuationSubring.exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom_of_isGalois F P q hP
      (IntermediateField.normalClosure F ↥K₁ (AlgebraicClosure ℚ))
  haveI := hQmax
  have hfix' : ∀ τ : ↥(IntermediateField.normalClosure F ↥K₁ (AlgebraicClosure ℚ)) ≃ₐ[F] ↥(IntermediateField.normalClosure F ↥K₁ (AlgebraicClosure ℚ)), τ ∈ Q.inertia (↥(IntermediateField.normalClosure F ↥K₁ (AlgebraicClosure ℚ)) ≃ₐ[F] ↥(IntermediateField.normalClosure F ↥K₁ (AlgebraicClosure ℚ))) → τ ⟨y, hyM⟩ = ⟨y, hyM⟩ := by
    intro τ hτ
    rw [← hQI] at hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hτ
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    exact hfix σ hσ
  have hy0' : (⟨y, hyM⟩ : ↥(IntermediateField.normalClosure F ↥K₁ (AlgebraicClosure ℚ))) ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  obtain ⟨n, hn⟩ := ValuationSubring.exists_valuation_mul_zpow_eq_one_of_forall_inertia_apply_eq
    F P q hP ϖ hϖP hirr (IntermediateField.normalClosure F ↥K₁ (AlgebraicClosure ℚ)) Q hQle hQlt ⟨y, hyM⟩ hy0' hfix'
  have hϖ1 := val_varpi_lt_one F P ϖ hϖP hirr
  have hϖ0 : algebraMap F (AlgebraicClosure ℚ) ϖ ≠ 0 := fun h => hirr.ne_zero (Subtype.ext (by simpa using h))

  have hn0 : n ≤ 0 := by
    by_contra hpos
    have hpos' : 0 < n := by omega
    have hk : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hpos'.le
    have hk0 : n.toNat ≠ 0 := by omega
    have hvy : P.valuation y ≤ 1 := (P.valuation_le_one_iff y).mpr hyP
    have hlt : P.valuation (y * algebraMap F (AlgebraicClosure ℚ) ϖ ^ n) < 1 := by
      rw [← hk, zpow_natCast, map_mul, map_pow]
      calc P.valuation y * P.valuation (algebraMap F (AlgebraicClosure ℚ) ϖ) ^ n.toNat
          ≤ 1 * P.valuation (algebraMap F (AlgebraicClosure ℚ) ϖ) ^ n.toNat := by gcongr
        _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le' hϖ1 hk0
    exact absurd hn hlt.ne
  refine ⟨(-n).toNat, y * algebraMap F (AlgebraicClosure ℚ) ϖ ^ n, by simpa using hn, ?_, ?_⟩
  · intro σ hσ
    rw [map_mul, map_zpow₀, hfix σ hσ, AlgEquiv.commutes]
  · rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hϖ0]
    have : n + ((-n).toNat : ℤ) = 0 := by omega
    rw [this, zpow_zero, mul_one]

set_option quotPrecheck false in
local notation "T′" => ↥(IntermediateField.fixedField (P.inertiaSubgroupIn F))
set_option quotPrecheck false in
local notation "R′" => ↥(P.comap (algebraMap ↥(IntermediateField.fixedField (P.inertiaSubgroupIn F)) (AlgebraicClosure ℚ)))

omit [Fact q.Prime] in
theorem coe_mem (x : R′) : ((x : T′) : AlgebraicClosure ℚ) ∈ P := x.2

omit [Fact q.Prime] in
theorem coe_fixed (x : R′) : ∀ σ ∈ P.inertiaSubgroupIn F, σ ((x : T′) : AlgebraicClosure ℚ) = ((x : T′) : AlgebraicClosure ℚ) :=
  fun σ hσ => (IntermediateField.mem_fixedField_iff _ _).mp (x : T′).2 σ hσ

omit [Fact q.Prime] in

theorem isUnit_of_val_eq_one (x : R′) (hx : P.valuation ((x : T′) : AlgebraicClosure ℚ) = 1) : IsUnit x := by
  have hx0 : ((x : T′) : AlgebraicClosure ℚ) ≠ 0 := fun h => by simp [h] at hx
  have hxT0 : (x : T′) ≠ 0 := fun h => hx0 (by rw [h]; rfl)
  have hinvP : (((x : T′)⁻¹ : T′) : AlgebraicClosure ℚ) ∈ P := by
    rw [← P.valuation_le_one_iff]
    have hci : (((x : T′)⁻¹ : T′) : AlgebraicClosure ℚ) = (((x : T′) : AlgebraicClosure ℚ))⁻¹ := by simp
    rw [hci, map_inv₀, hx, inv_one]
  exact IsUnit.of_mul_eq_one ⟨(x : T′)⁻¹, hinvP⟩ (Subtype.ext (mul_inv_cancel₀ hxT0))

theorem main (hP : P.LiesOverPrime q) (ϖ : F) (hϖP : algebraMap F (AlgebraicClosure ℚ) ϖ ∈ P)
    (hirr : Irreducible (⟨ϖ, hϖP⟩ : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ))))) :
    IsDiscreteValuationRing R′ ∧
      Irreducible ((⟨⟨algebraMap F (AlgebraicClosure ℚ) ϖ, IntermediateField.algebraMap_mem _ ϖ⟩, hϖP⟩ : R′)) ∧
      CharZero R′ ∧
      ∀ y : AlgebraicClosure ℚ, y ∈ P → (∀ σ ∈ P.inertiaSubgroupIn F, σ y = y) →
        ∃ x : R′, ((x : T′) : AlgebraicClosure ℚ) = y := by
  classical
  set ϖR : R′ := ⟨⟨algebraMap F (AlgebraicClosure ℚ) ϖ, IntermediateField.algebraMap_mem _ ϖ⟩, hϖP⟩ with hϖR
  have hϖRcoe : ((ϖR : T′) : AlgebraicClosure ℚ) = algebraMap F (AlgebraicClosure ℚ) ϖ := rfl
  have hϖ1 := val_varpi_lt_one F P ϖ hϖP hirr
  have hϖ0 : algebraMap F (AlgebraicClosure ℚ) ϖ ≠ 0 := fun h => hirr.ne_zero (Subtype.ext (by simpa using h))

  have hcoe_mul : ∀ a b : R′, (((a * b : R′) : T′) : AlgebraicClosure ℚ) =
      ((a : T′) : AlgebraicClosure ℚ) * ((b : T′) : AlgebraicClosure ℚ) := fun _ _ => rfl
  have hcoe_pow : ∀ (a : R′) (m : ℕ), (((a ^ m : R′) : T′) : AlgebraicClosure ℚ) =
      ((a : T′) : AlgebraicClosure ℚ) ^ m := by
    intro a m; induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, hcoe_mul, ih, pow_succ]

  have hϖnu : ¬ IsUnit ϖR := by
    intro hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have h1 : P.valuation (((ϖR * w : R′) : T′) : AlgebraicClosure ℚ) = 1 := by rw [hw]; exact map_one _
    rw [hcoe_mul, map_mul, hϖRcoe] at h1
    have hle : P.valuation ((w : T′) : AlgebraicClosure ℚ) ≤ 1 := (P.valuation_le_one_iff _).mpr (coe_mem F P w)
    have : P.valuation (algebraMap F (AlgebraicClosure ℚ) ϖ) * P.valuation ((w : T′) : AlgebraicClosure ℚ) < 1 :=
      calc _ ≤ P.valuation (algebraMap F (AlgebraicClosure ℚ) ϖ) * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact hϖ1
    exact absurd h1 this.ne

  have hfac : ∀ x : R′, x ≠ 0 → ∃ (m : ℕ) (u : R′), IsUnit u ∧ x = u * ϖR ^ m := by
    intro x hx
    have hx0 : ((x : T′) : AlgebraicClosure ℚ) ≠ 0 := fun h => hx (Subtype.ext (Subtype.ext h))
    obtain ⟨m, u, hu1, hufix, hxu⟩ := key F P q hP ϖ hϖP hirr _ hx0 (coe_mem F P x) (coe_fixed F P x)
    have huP : u ∈ P := (P.valuation_le_one_iff u).mp hu1.le
    have huT : u ∈ IntermediateField.fixedField (P.inertiaSubgroupIn F) :=
      (IntermediateField.mem_fixedField_iff _ _).mpr hufix
    refine ⟨m, ⟨⟨u, huT⟩, huP⟩, isUnit_of_val_eq_one F P _ hu1, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    show ((x : T′) : AlgebraicClosure ℚ) = (((⟨⟨u, huT⟩, huP⟩ * ϖR ^ m : R′) : T′) : AlgebraicClosure ℚ)
    rw [hcoe_mul, hcoe_pow, hϖRcoe]
    exact hxu

  have hirrR : Irreducible ϖR := by
    refine ⟨hϖnu, fun a b hab => ?_⟩
    have ha0 : a ≠ 0 := by rintro rfl; exact hirr.ne_zero (Subtype.ext (by
      have := congrArg (fun z : R′ => ((z : T′) : AlgebraicClosure ℚ)) hab
      simpa [hcoe_mul, hϖRcoe] using this))
    have hb0 : b ≠ 0 := by rintro rfl; exact hirr.ne_zero (Subtype.ext (by
      have := congrArg (fun z : R′ => ((z : T′) : AlgebraicClosure ℚ)) hab
      simpa [hcoe_mul, hϖRcoe] using this))
    obtain ⟨i, ua, hua, rfl⟩ := hfac a ha0
    obtain ⟨j, ub, hub, rfl⟩ := hfac b hb0
    rcases Nat.eq_zero_or_pos i with hi | hi
    · left; simpa [hi] using hua
    rcases Nat.eq_zero_or_pos j with hj | hj
    · right; simpa [hj] using hub

    exfalso
    have hv := congrArg (fun z : R′ => P.valuation ((z : T′) : AlgebraicClosure ℚ)) hab
    simp only [hcoe_mul, hcoe_pow, hϖRcoe, map_mul, map_pow] at hv
    have hua1 : P.valuation ((ua : T′) : AlgebraicClosure ℚ) ≤ 1 := (P.valuation_le_one_iff _).mpr (coe_mem F P ua)
    have hub1 : P.valuation ((ub : T′) : AlgebraicClosure ℚ) ≤ 1 := (P.valuation_le_one_iff _).mpr (coe_mem F P ub)
    have hvϖ := hϖ1
    set V := P.valuation (algebraMap F (AlgebraicClosure ℚ) ϖ) with hV
    have hpos : 0 < V := by
      rw [hV]; exact (Valuation.pos_iff _).mpr hϖ0
    have hpi : V ^ i ≤ V := pow_le_of_le_one zero_le' hvϖ.le (Nat.pos_iff_ne_zero.mp hi)
    have hpj : V ^ j ≤ V := pow_le_of_le_one zero_le' hvϖ.le (Nat.pos_iff_ne_zero.mp hj)
    have h1 : P.valuation ((ua : T′) : AlgebraicClosure ℚ) * V ^ i ≤ V :=
      (mul_le_mul' hua1 hpi).trans_eq (one_mul V)
    have h2 : P.valuation ((ub : T′) : AlgebraicClosure ℚ) * V ^ j ≤ V :=
      (mul_le_mul' hub1 hpj).trans_eq (one_mul V)
    have hprod := mul_le_mul' h1 h2
    have hVV : V * V < V := by
      have := mul_lt_mul_of_pos_left hvϖ hpos
      rwa [mul_one] at this
    exact absurd hv.symm (lt_of_le_of_lt hprod hVV).ne
  refine ⟨?_, hirrR, (algebraMap R′ T′).charZero, ?_⟩
  · exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨ϖR, hirrR, fun {x} hx => by
        obtain ⟨m, u, hu, rfl⟩ := hfac x hx
        exact ⟨m, hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩⟩
  · intro y hyP hyfix
    exact ⟨⟨⟨y, (IntermediateField.mem_fixedField_iff _ _).mpr hyfix⟩, hyP⟩, rfl⟩

end InertiaFieldDiscreteValuation

theorem solution
    (F : Type) [Field F] [NumberField F] [Algebra F (AlgebraicClosure ℚ)]
    (P : ValuationSubring (AlgebraicClosure ℚ)) (q : ℕ) [Fact q.Prime] (hP : P.LiesOverPrime q)
    (ϖ : F) (hϖP : algebraMap F (AlgebraicClosure ℚ) ϖ ∈ P)
    (hirr : Irreducible (⟨ϖ, hϖP⟩ : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ))))) :
    IsDiscreteValuationRing
        ↥(P.comap (algebraMap ↥(IntermediateField.fixedField (P.inertiaSubgroupIn F)) (AlgebraicClosure ℚ))) ∧
      Irreducible ((⟨⟨algebraMap F (AlgebraicClosure ℚ) ϖ, IntermediateField.algebraMap_mem _ ϖ⟩, hϖP⟩ :
        ↥(P.comap (algebraMap ↥(IntermediateField.fixedField (P.inertiaSubgroupIn F)) (AlgebraicClosure ℚ))))) ∧
      CharZero
        ↥(P.comap (algebraMap ↥(IntermediateField.fixedField (P.inertiaSubgroupIn F)) (AlgebraicClosure ℚ))) ∧
      ∀ y : AlgebraicClosure ℚ, y ∈ P → (∀ σ ∈ P.inertiaSubgroupIn F, σ y = y) →
        ∃ x : ↥(P.comap (algebraMap ↥(IntermediateField.fixedField (P.inertiaSubgroupIn F)) (AlgebraicClosure ℚ))),
          ((x : ↥(IntermediateField.fixedField (P.inertiaSubgroupIn F))) : AlgebraicClosure ℚ) = y :=
  InertiaFieldDiscreteValuation.main F P q hP ϖ hϖP hirr
end S_ValuationSubring_isDiscreteValuationRing_comap_fixedField_inertiaSubgroupIn_of_irreducible
end FermatProofs
end
section

set_option autoImplicit false

theorem ValuationSubring.isDiscreteValuationRing_comap_fixedField_inertiaSubgroupIn_of_irreducible
    (F : Type) [Field F] [NumberField F] [Algebra F (AlgebraicClosure ℚ)]
    (P : ValuationSubring (AlgebraicClosure ℚ)) (q : ℕ) [Fact q.Prime] (hP : P.LiesOverPrime q)
    (ϖ : F) (hϖP : algebraMap F (AlgebraicClosure ℚ) ϖ ∈ P)
    (hirr : Irreducible (⟨ϖ, hϖP⟩ : ↥(P.comap (algebraMap F (AlgebraicClosure ℚ))))) :
    IsDiscreteValuationRing
        ↥(P.comap (algebraMap ↥(IntermediateField.fixedField (P.inertiaSubgroupIn F)) (AlgebraicClosure ℚ))) ∧
      Irreducible ((⟨⟨algebraMap F (AlgebraicClosure ℚ) ϖ, IntermediateField.algebraMap_mem _ ϖ⟩, hϖP⟩ :
        ↥(P.comap (algebraMap ↥(IntermediateField.fixedField (P.inertiaSubgroupIn F)) (AlgebraicClosure ℚ))))) ∧
      CharZero
        ↥(P.comap (algebraMap ↥(IntermediateField.fixedField (P.inertiaSubgroupIn F)) (AlgebraicClosure ℚ))) ∧
      ∀ y : AlgebraicClosure ℚ, y ∈ P → (∀ σ ∈ P.inertiaSubgroupIn F, σ y = y) →
        ∃ x : ↥(P.comap (algebraMap ↥(IntermediateField.fixedField (P.inertiaSubgroupIn F)) (AlgebraicClosure ℚ))),
          ((x : ↥(IntermediateField.fixedField (P.inertiaSubgroupIn F))) : AlgebraicClosure ℚ) = y := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_isDiscreteValuationRing_comap_fixedField_inertiaSubgroupIn_of_irreducible.solution
end
