import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.PrescribedSupportElement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.ClassGroupFinite
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open IntermediateField IntermediateField.algebraAdjoinAdjoin IsDedekindDomain FrobeniusLevelData FunctionFieldCuspElement

private theorem algebraMap_mem_valuationSubring_of_finite {k L : Type} [Field k] [Finite k] [Field L] [Algebra k L]
    (v : ValuationSubring L) (c : k) : algebraMap k L c ∈ v := by
  haveI := Fintype.ofFinite k
  by_cases hc : c = 0
  · rw [hc, map_zero]; exact v.zero_mem
  have h1 : (algebraMap k L c) ^ (Fintype.card k - 1) = 1 := by
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one c hc, map_one]
  have hn : Fintype.card k - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := k); omega
  rw [← v.valuation_le_one_iff]
  by_contra h
  have h2 := one_lt_pow₀ (not_le.1 h) hn
  rw [← map_pow, h1, map_one] at h2
  exact lt_irrefl _ h2

private theorem inv_notMem_of_valuation_lt_one₃ {L : Type} [Field L] (v : ValuationSubring L) (x : L) (hx : x ≠ 0)
    (h : v.valuation x < 1) : x⁻¹ ∉ v := by
  intro hi
  have h2 := (v.valuation_le_one_iff _).2 hi
  rw [map_inv₀] at h2
  have h0 : 0 < v.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  exact absurd h ((not_lt.2 ((inv_le_one₀ h0).1 h2)))

theorem cuspElement_of_integral_generators (X : FrobeniusLevelData) (hX : X.IsFrobeniusLevelData) (ht : Transcendental X.k (X.red X.Dt.y))
    (hD : X.red ((X.D0.map (algebraMap X.Wk X.A)).eval X.Dt.y) ∈ ReducedCoordinateRing X) (hyD : X.yD ≠ 0)
    (hfg : ∃ G : Finset X.K, (∀ g ∈ G, IsIntegral (ReducedCoordinateRing X) g) ∧
      ∀ o : X.K, IsIntegral (ReducedCoordinateRing X) o → o ∈ Algebra.adjoin (ReducedCoordinateRing X) (G : Set X.K)) : IntegralClosureFacts X := by
  obtain ⟨-, -, -, hfin, -, hp, -, -, -, -, -, -, -, hfd, hgal, -, -, -, hrange, -, hist, -⟩ := hX
  haveI := hfin
  haveI := Fintype.ofFinite X.k
  set y := X.red X.Dt.y with hy
  haveI : FiniteDimensional X.k⟮y⟯ X.K := hfd
  haveI : IsGalois X.k⟮y⟯ X.K := hgal
  haveI : Algebra.IsSeparable X.k⟮y⟯ X.K := inferInstance
  let A := ReducedCoordinateRing X
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective
    (Polynomial.algEquivOfTranscendental X.k y ht).toRingHom (AlgEquiv.surjective _)
  haveI : IsDedekindDomain A := inferInstance
  let O := integralClosure A X.K
  haveI : IsDedekindDomain O := integralClosure.isDedekindDomain A X.k⟮y⟯ X.K
  haveI : IsFractionRing O X.K := IsIntegralClosure.isFractionRing_of_finite_extension A X.k⟮y⟯ X.K O
  haveI : Finite (ClassGroup O) := finite_classGroup_integralClosure_adjoin y ht
  have hy0 : y ≠ 0 := fun h => ht (by rw [h]; exact isAlgebraic_zero)
  have hOv : ∀ v : ValuationSubring X.K, y ∈ v → ∀ o : O, (o : X.K) ∈ v := by
    intro v hyv o
    let S : Subalgebra X.k X.K := { v.toSubring.toSubsemiring with
      algebraMap_mem' := fun c => algebraMap_mem_valuationSubring_of_finite v c }
    have hAS : A ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hyv)
    have hA : ∀ a : A, (a : X.K) ∈ v := fun a => hAS a.2
    let : Algebra A v := (RingHom.codRestrict (algebraMap A X.K) v hA).toAlgebra
    have : IsScalarTower A v X.K := IsScalarTower.of_algebraMap_eq (fun a => rfl)
    have hint : IsIntegral v (o : X.K) := (o.2 : IsIntegral A (o : X.K)).tower_top
    obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := v) (K := X.K)).1 hint
    rw [← hw]
    exact w.2
  let yA : A := ⟨y, Algebra.subset_adjoin rfl⟩
  let yO : O := ⟨y, isIntegral_algebraMap (x := yA)⟩
  let DA : A := ⟨_, hD⟩
  let DO : O := ⟨_, isIntegral_algebraMap (x := DA)⟩
  let yDO : O := yO * DO
  have hyDO : (yDO : X.K) = X.yD := rfl
  have hyD0 : yDO ≠ 0 := fun h => hyD (by rw [← hyDO, h]; rfl)
  let Cu : HeightOneSpectrum O → Prop := fun w => X.Cusp (AdicValuationSubring (K := X.K) w)
  have hCu : ∀ w, Cu w → yDO ∈ w.asIdeal := by
    intro w hw
    rw [← w.valuation_lt_one_iff_mem (K := X.K), ← adicValuationSubring_valuation_lt_one_iff]
    exact hw.2.2.1
  have hyC : ∀ w : HeightOneSpectrum O, yO ∈ w.asIdeal → Cu w := by
    intro w hw
    have hyl : (AdicValuationSubring (K := X.K) w).valuation y < 1 := by
      rw [adicValuationSubring_valuation_lt_one_iff]; exact (w.valuation_lt_one_iff_mem (K := X.K) yO).2 hw
    refine ⟨adicValuationSubring_ne_top w, algebraMap_mem_adicValuationSubring w yO, ?_, X.ist, Or.inr ?_⟩
    · rw [← hyDO, adicValuationSubring_valuation_lt_one_iff]
      exact (w.valuation_lt_one_iff_mem (K := X.K) yDO).2 (w.asIdeal.mul_mem_right DO hw)
    · have hb : X.hb X.ist = y ^ (X.p ^ X.b) := by
        rw [FrobeniusLevelData.hb, hist, map_pow]
      rw [hb]
      refine inv_notMem_of_valuation_lt_one₃ _ _ (pow_ne_zero _ hy0) ?_
      rw [map_pow]
      exact pow_lt_one₀ zero_le' hyl (pow_ne_zero _ hp.ne_zero)
  obtain ⟨s, hs0, hsC, ⟨m, o, hmo⟩, hsx⟩ := exists_element_vanishing_at_primes (K := X.K) Cu yDO hyD0 hCu
  have hvw : ∀ v : ValuationSubring X.K, v ≠ ⊤ → y ∈ v →
      ∃ w : HeightOneSpectrum O, v = AdicValuationSubring w := fun v htop hyv =>
    exists_eq_adicValuationSubring_of_ne_top v (hOv v hyv) htop
  have hnc : ∀ w : HeightOneSpectrum O, ¬ Cu w → ∀ i,
      X.hb i ∈ AdicValuationSubring (K := X.K) w ∧ (X.hb i)⁻¹ ∈ AdicValuationSubring (K := X.K) w := by
    intro w hw i
    have hinv : (X.hb i)⁻¹ = X.red (((X.h i)⁻¹ : X.Aˣ) : X.A) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [FrobeniusLevelData.hb, ← map_mul, Units.mul_inv, map_one]
    by_cases hlt : (AdicValuationSubring (K := X.K) w).valuation X.yD < 1
    · have := hw
      simp only [Cu, FrobeniusLevelData.Cusp, not_and, not_exists, not_or, not_not] at this
      exact this (adicValuationSubring_ne_top w) (algebraMap_mem_adicValuationSubring w yO) hlt i
    · have h1 : (AdicValuationSubring (K := X.K) w).valuation X.yD = 1 :=
        le_antisymm (((AdicValuationSubring (K := X.K) w).valuation_le_one_iff _).2 (algebraMap_mem_adicValuationSubring w yDO))
          (not_lt.1 hlt)
      have hr : ∀ z ∈ Set.range X.red, z ∈ AdicValuationSubring (K := X.K) w := by
        intro z hz
        rw [hrange] at hz
        obtain ⟨o', ho', j, rfl⟩ := hz
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, h1, one_pow, div_one,
          ValuationSubring.valuation_le_one_iff]
        exact algebraMap_mem_adicValuationSubring w (⟨o', ho'⟩ : O)
      refine ⟨hr _ ⟨_, rfl⟩, ?_⟩
      rw [hinv]
      exact hr _ ⟨_, rfl⟩
  refine ⟨hyD, hfg, (s : X.K), s.2, fun h => hs0 (Subtype.ext h), ?_, ?_, ?_, ?_⟩
  · intro v htop hyv
    obtain ⟨w, rfl⟩ := hvw v htop hyv
    rw [adicValuationSubring_valuation_lt_one_iff]
    exact (w.valuation_lt_one_iff_mem (K := X.K) s).trans (hsC w)
  · refine ⟨m, (o : X.K), o.2, ?_⟩
    rw [← hyDO]
    have := congrArg (fun z : O => (z : X.K)) hmo
    simpa using this
  · obtain ⟨N, b, hb⟩ := hsx y⁻¹ (fun w hw => by
      have hyw : yO ∉ w.asIdeal := fun h => hw (hyC w h)
      rw [mem_adicValuationSubring_iff, map_inv₀]
      have h1 : w.valuation X.K y = 1 := le_antisymm (w.valuation_le_one (K := X.K) yO)
        (not_lt.1 fun h => hyw ((w.valuation_lt_one_iff_mem (K := X.K) yO).1 h))
      rw [h1, inv_one])
    refine ⟨N, (b : X.K), b.2, ?_⟩
    calc (s : X.K) ^ N = ((s : X.K) ^ N * y⁻¹) * y := by
          rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one]
      _ = y * (b : X.K) := by rw [show (s : X.K) ^ N * y⁻¹ = (b : X.K) from hb, mul_comm]
  · intro i
    obtain ⟨N1, b1, hb1⟩ := hsx (X.hb i) (fun w hw => (hnc w hw i).1)
    obtain ⟨N2, b2, hb2⟩ := hsx (X.hb i)⁻¹ (fun w hw => (hnc w hw i).2)
    refine ⟨N1 + N2, ?_, ?_⟩
    · have e : (s : X.K) ^ (N1 + N2) * X.hb i = (s : X.K) ^ N2 * (b1 : X.K) := by
        rw [← show (s : X.K) ^ N1 * X.hb i = (b1 : X.K) from hb1]; ring
      rw [e]
      exact (IsIntegral.pow s.2 N2).mul b1.2
    · have e : (s : X.K) ^ (N1 + N2) * (X.hb i)⁻¹ = (s : X.K) ^ N1 * (b2 : X.K) := by
        rw [← show (s : X.K) ^ N2 * (X.hb i)⁻¹ = (b2 : X.K) from hb2]; ring
      rw [e]
      exact (IsIntegral.pow s.2 N1).mul b2.2

end Hzk
end G
end PadicSections
