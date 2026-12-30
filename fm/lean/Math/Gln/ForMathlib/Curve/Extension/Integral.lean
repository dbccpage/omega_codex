import Gln.ForMathlib.Curve.Place
import Gln.ForMathlib.Field.LinearDisjointness.Basic
import Gln.ForMathlib.Valuation.Extension.Basic
import Gln.ForMathlib.Valuation.Basic
import Gln.ForMathlib.Valuation.LocalAt
later_mathlib

open FunctionField IntermediateField IsDedekindDomain Module Polynomial WithZero
open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace Place

def algEquivRing (P : Place k K) {S : Subalgebra k K} (eq : (S : Set K) = P.ring) :
    S ≃ₐ[k] P.ring :=
  .ofRingEquiv (f := .subringCongr (s := S.toSubring) (t := P.ring.toSubring)
    (SetLike.coe_injective eq)) fun _ ↦ rfl

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra A K]
  [IsScalarTower k A K] [IsFractionRing A K]

variable (k K) in
def ofPrime (p : HeightOneSpectrum A) : Place k K :=
  ⟨p.valuation K, p.valuation_surjective K, Valuation.IsTrivialOn.eq_one⟩

theorem exists_ofPrime_eq (P : Place k K) (regular : ∀ a, P.1 (algebraMap A K a) ≤ 1) :
    ∃ p : HeightOneSpectrum A, ofPrime k K p = P :=
  (P.ring.exists_eq_valuationSubring_adic P.ring_ne_top regular).imp fun _ eq ↦ eq_of_ring_le eq.ge

end Place

variable [IsFunctionField k K]

theorem exists_place_ring_eq_of_ne_top (V : ValuationSubring K) (hk : ∀ a, algebraMap k K a ∈ V)
    (hV : V ≠ ⊤) :
    ∃ P : Place k K, P.ring = V := by
  obtain ⟨t, htV, -, finite, separable⟩ := IsFunctionField.exists_isSeparating_mem k V
  let A := integralClosure (Algebra.adjoin k {t}) K
  have : IsDedekindDomain A := integralClosure.isDedekindDomain _ k⟮t⟯ K
  have : IsFractionRing A K := integralClosure.isFractionRing_of_finite_extension k⟮t⟯ K
  obtain ⟨p, rfl⟩ := V.exists_eq_valuationSubring_adic (A := A) hV
    fun f ↦ isIntegral_adjoin_iff_forall_valuationSubring.1 f.2 V hk (by simpa)
  exact ⟨.ofPrime k K p, rfl⟩

theorem eq_top_or_exists_ring_eq (O : ValuationSubring K) (constants : ∀ a, algebraMap k K a ∈ O) :
    O = ⊤ ∨ ∃ Q : Place k K, Q.ring = O :=
  (em _).imp_right (exists_place_ring_eq_of_ne_top O constants)

theorem isIntegral_iff_valuation_le_one {R : Type*} [CommRing R] [Algebra k R] [Algebra R K]
    [IsScalarTower k R K] {f : K} : IsIntegral R f ↔
      ∀ P : Place k K, (∀ r, P.1 (algebraMap R K r) ≤ 1) → P.1 f ≤ 1 := by
  rw [isIntegral_iff_forall_mem_valuationSubring]
  refine ⟨fun hf P ↦ hf P.ring, fun hf V hRV ↦ ?_⟩
  have hkV (a : k) : algebraMap k K a ∈ V := by
    rw [IsScalarTower.algebraMap_apply k R K]
    exact hRV _
  obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq V hkV
  · exact ValuationSubring.mem_top f
  · exact hf P hRV

theorem mem_regularOn_finitePlaces_iff {t f : K} :
    f ∈ regularOn k (finitePlaces k t) ↔ IsIntegral (Algebra.adjoin k {t}) f := by
  have adjoin_le : Algebra.adjoin k {t} ≤ regularOn k (finitePlaces k t) :=
    Algebra.adjoin_singleton_le fun _ hP ↦ hP
  have finite_iff (P : Place k K) :
      P ∈ finitePlaces k t ↔ ∀ r, P.1 (algebraMap (Algebra.adjoin k {t}) K r) ≤ 1 :=
    ⟨fun hP r ↦ adjoin_le r.2 P hP, fun hP ↦ hP ⟨t, Algebra.self_mem_adjoin_singleton k t⟩⟩
  simp only [mem_regularOn, isIntegral_iff_valuation_le_one (k := k), finite_iff]

theorem regularOn_finitePlaces (t : K) : regularOn k (finitePlaces k t) =
    (integralClosure (Algebra.adjoin k {t}) K).restrictScalars k :=
  Subalgebra.ext fun _ ↦ mem_regularOn_finitePlaces_iff

theorem isAlgebraic_iff_valuation_le_one {f : K} :
    IsAlgebraic k f ↔ ∀ P : Place k K, P.1 f ≤ 1 := by
  rw [isAlgebraic_iff_isIntegral, isIntegral_iff_valuation_le_one (k := k)]
  exact forall_congr' fun P ↦ imp_iff_right P.algebraMap_mem_ring

theorem exists_ord_neg_of_transcendental {f : K} (hf : Transcendental k f) :
    ∃ P : Place k K, P.ord f < 0 := by
  by_contra! no_pole
  exact hf (isAlgebraic_iff_valuation_le_one.mpr fun P ↦ P.valuation_le_one_iff.mpr (no_pole P))

instance : Infinite (Place k K) := by
  refine ⟨fun _ ↦ ?_⟩
  obtain ⟨f, hf, largest⟩ := exists_maximalFor_of_wellFoundedGT (Transcendental k)
    (fun f : K ↦ {P : Place k K | 1 < P.1 f}) (IsFunctionField.exists_isSeparating.imp fun _ ht ↦ ht.transcendental)
  have keeps (g : K) (P : Place k K) (pole : 1 < P.1 g) : 1 < P.1 (g + g⁻¹) := by
    rwa [P.1.map_add_eq_of_lt_left (by simpa using (inv_lt_one_of_one_lt₀ pole).trans pole)]
  obtain ⟨P, zero : P.ord f⁻¹ < 0⟩ :=
    exists_ord_neg_of_transcendental (IsAlgebraic.inv_iff.not.2 hf)
  have new : 1 < P.1 (f + f⁻¹) := by
    simpa [add_comm] using keeps f⁻¹ P (P.one_lt_valuation_iff.2 zero)
  have nonconstant : Transcendental k (f + f⁻¹) :=
    P.transcendental_of_ord_ne_zero (P.one_lt_valuation_iff.1 new).ne
  have pole : P.ord f < 0 := P.one_lt_valuation_iff.1 (largest nonconstant (keeps f) new)
  rw [P.ord_inv] at zero
  omega

theorem exists_algebraMap_eq_of_valuation_le_one [IsIntegrallyClosedIn k K] {f : K}
    (hf : ∀ P : Place k K, P.1 f ≤ 1) : ∃ a, algebraMap k K a = f :=
  IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (isAlgebraic_iff_valuation_le_one.mpr hf).isIntegral

namespace IsSeparating

variable {t : K} (ht : IsSeparating k t)
include ht

theorem isDedekindDomain_regularOn : IsDedekindDomain (regularOn k (finitePlaces k t)) := by
  obtain ⟨-, finite, separable⟩ := ht
  rw [regularOn_finitePlaces]
  exact integralClosure.isDedekindDomain (Algebra.adjoin k {t}) k⟮t⟯ K

theorem finiteType_regularOn : Algebra.FiniteType k (regularOn k (finitePlaces k t)) := by
  obtain ⟨-, finite, separable⟩ := ht
  rw [regularOn_finitePlaces]
  exact Algebra.finiteType_integralClosure_adjoin k

theorem isFractionRing_regularOn : IsFractionRing (regularOn k (finitePlaces k t)) K := by
  have := ht.finite
  rw [regularOn_finitePlaces]
  exact integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {t}) k⟮t⟯ K

theorem exists_mul_mem_regularOn {P : Place k K} (hP : P ∈ finitePlaces k t) {f : K}
    (hf : P.1 f ≤ 1) : ∃ s ∈ regularOn k (finitePlaces k t),
      P.1 s = 1 ∧ s * f ∈ regularOn k (finitePlaces k t) := by
  have := ht.isDedekindDomain_regularOn
  have := ht.isFractionRing_regularOn
  obtain ⟨p, rfl⟩ := P.exists_ofPrime_eq (A := regularOn k (finitePlaces k t)) fun a ↦ a.2 P hP
  obtain ⟨a, ⟨s, hs⟩, (mul_eq : f * s = a)⟩ := p.exists_primeCompl_mul_eq_of_integer f hf
  exact ⟨s, s.2, p.valuation_eq_one_iff_notMem.mpr hs, by simp [mul_comm _ f, mul_eq]⟩

theorem exists_mem_regularOn_ord_eq_one {P : Place k K} (hP : P ∈ finitePlaces k t) :
    ∃ u ∈ regularOn k (finitePlaces k t), P.ord u = 1 := by
  obtain ⟨s, -, unit, regular⟩ :=
    ht.exists_mul_mem_regularOn hP (f := P.uniformizer) (P.valuation_le_one_iff.2 (by simp))
  exact ⟨_, regular, P.ord_eq_neg_of_valuation_eq_exp (n := -1) (by simp [unit])⟩

theorem coe_localAt_eq {B : Subalgebra k K} (le : regularOn k (finitePlaces k t) ≤ B)
    {W : ValuationSubring K} (hW : (B : Set K) ⊆ W) : (localAt B W : Set K) = W := by
  refine (dominates_localAt hW).subset.antisymm fun f hf ↦ localAt_mono le W ?_
  obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq W fun a ↦ hW (B.algebraMap_mem a)
  · simp [localAt_top_eq_top_iff.2 ht.isFractionRing_regularOn]
  · obtain ⟨s, hs, unit, mem⟩ := ht.exists_mul_mem_regularOn (hW (le fun _ ↦ id)) hf
    exact ⟨s, hs, P.1.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.1 unit, mem⟩

end IsSeparating

instance Place.essFiniteType (P : Place k K) : Algebra.EssFiniteType k P.ring := by
  obtain ⟨t, hP, ht⟩ := IsFunctionField.exists_isSeparating_mem k P.ring
  have := ht.finiteType_regularOn
  exact (Algebra.EssFiniteType.iff_of_algEquiv
    (P.algEquivRing (ht.coe_localAt_eq le_rfl fun f hf ↦ hf P hP))).1 inferInstance

theorem finite_setOf_one_lt_valuation (f : K) : {P : Place k K | 1 < P.1 f}.Finite := by
  have chart {t : K} (ht : IsSeparating k t) : {P ∈ finitePlaces k t | 1 < P.1 f}.Finite := by
    let A := regularOn k (finitePlaces k t)
    have := ht.isDedekindDomain_regularOn
    have := ht.isFractionRing_regularOn
    refine ((HeightOneSpectrum.Support.finite A f).image (Place.ofPrime k K)).subset ?_
    rintro P ⟨finite, pole⟩
    obtain ⟨p, rfl⟩ := P.exists_ofPrime_eq (A := A) fun a ↦ a.2 P finite
    exact ⟨p, pole, rfl⟩
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  exact ((chart ht).union (chart ht.inv)).subset fun P pole ↦ (P.ring.mem_or_inv_mem t).imp
    (⟨·, pole⟩) (⟨·, pole⟩)

theorem finite_setOf_valuationSubring_notMem (f : K) :
    {O : ValuationSubring K | O.IsOver k ∧ f ∉ O}.Finite := by
  refine ((finite_setOf_one_lt_valuation (k := k) f).image Place.ring).subset ?_
  rintro O ⟨constants, pole⟩
  obtain ⟨P, rfl⟩ := exists_place_ring_eq_of_ne_top O constants fun top ↦ pole (top.ge trivial)
  exact ⟨P, show 1 < P.1 f from lt_of_not_ge pole, rfl⟩

variable (k) in
theorem eventually_valuation_le_one (f : K) : ∀ᶠ P : Place k K in .cofinite, P.1 f ≤ 1 := by
  simpa using finite_setOf_one_lt_valuation f

theorem exists_place_ring_le_valuationSubring (O : ValuationSubring K)
    (constants : ∀ a, algebraMap k K a ∈ O) :
    ∃ Q : Place k K, Q.ring ≤ O := by
  obtain rfl | ⟨Q, rfl⟩ := eq_top_or_exists_ring_eq O constants
  · exact ⟨Classical.arbitrary _, le_top⟩
  · exact ⟨Q, le_rfl⟩

end Curve
