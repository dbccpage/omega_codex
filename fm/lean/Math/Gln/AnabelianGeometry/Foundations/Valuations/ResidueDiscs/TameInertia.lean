import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.PrincipalUnits
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.FiniteLevel
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.ValueComparison
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.AlgebraicResidues
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace TameInertiaPrimeToChar

open B PrincipalUnitsValuation

theorem inert {k K Om : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (hK : IsFunField k K) [Field Om] [Algebra K Om] [Algebra.IsAlgebraic K Om]
    (O : ValuationSubring Om) (V : HPlace k K) (hOV : O.comap (algebraMap K Om) = V.1)
    (τ : Om ≃ₐ[K] Om) (hτ : ∀ x, τ x ∈ O ↔ x ∈ O) : FrobeniusTraceConstantExtension.MemInertiaGroupOfValuation O τ := by
  refine ⟨fun y => (hτ y).symm, fun y hy => ?_⟩
  have hdeg : V.deg = 1 := (PadicSections.V.CBaseT_base k K hK).2.2.2.2.2.1 V
  have hk : ∀ c : k, algebraMap K Om (algebraMap k K c) ∈ O := by
    intro c
    have h : algebraMap k K c ∈ V.1 := V.2.1 c
    rw [← hOV] at h
    exact h
  have hres : ∀ a : K, O.valuation (algebraMap K Om a) ≤ 1 →
      ∃ c : k, O.valuation (algebraMap K Om a - algebraMap K Om (algebraMap k K c)) < 1 := by
    intro a ha
    have ha' : V.1.valuation a ≤ 1 := by
      have h := (valuation_algebraMap_le_iff_of_comap_eq hOV a 1).1
      rw [map_one, map_one] at h
      rw [← map_one V.1.valuation]
      exact h ha
    obtain ⟨c, hc⟩ := exists_const_valuation_sub_lt_one₂ V hdeg a ha'
    exact ⟨c, by rw [← map_sub]; exact (valuation_algebraMap_lt_one_iff_of_comap_eq₃ hOV _).2 hc⟩
  obtain ⟨c, hc⟩ := towersResA_main O hk hres y (Algebra.IsAlgebraic.isAlgebraic y) hy
  set cc := algebraMap K Om (algebraMap k K c)
  have hτc : τ cc = cc := τ.commutes _
  have e : τ y - y = τ (y - cc) - (y - cc) := by rw [map_sub, hτc]; ring
  rw [e]
  have h1 : O.valuation (τ (y - cc)) < 1 := keep_lt O (fun z => (hτ z).symm) hc
  have e2 : τ (y - cc) - (y - cc) = τ (y - cc) + -(y - cc) := sub_eq_add_neg _ _
  rw [e2]
  exact Valuation.map_add_lt _ h1 (by rwa [Valuation.map_neg])

theorem key {k K Om : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (hK : IsFunField k K) [Field Om] [Algebra K Om] [IsAlgClosure K Om]
    (O : ValuationSubring Om) (V : HPlace k K) (hOV : O.comap (algebraMap K Om) = V.1)
    (t : K) (ht : IsUnif V t) (x : Om) (hx : x ≠ 0)
    (hin : ∀ τ : Om ≃ₐ[K] Om, FrobeniusTraceConstantExtension.MemInertiaGroupOfValuation O τ → O.valuation (τ x - x) < O.valuation x)
    (r : ℕ) (hr : r.Prime) (hrk : (r : k) ≠ 0) (s : ℕ) (M : ℤ)
    (hxM : O.valuation x ^ (r * s) = O.valuation (algebraMap K Om t) ^ M) : (r : ℤ) ∣ M := by
  have : IsAlgClosed Om := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Om := IsAlgClosure.isAlgebraic
  by_contra hM
  have ht0 : t ≠ 0 := isUnif_ne_zero₃ V ht
  have htO : algebraMap K Om t ≠ 0 := (map_ne_zero _).2 ht0
  have hpar : isParameterForValuationSubring O t :=
    ⟨(Valuation.ne_zero_iff _).2 htO, (valuation_algebraMap_lt_one_iff_of_comap_eq₃ hOV t).2 ht.1,
      fun b hb => (valuation_algebraMap_le_iff_of_comap_eq hOV b t).2 (ht.2 b ((valuation_algebraMap_lt_one_iff_of_comap_eq₃ hOV b).1 hb))⟩
  obtain ⟨pi, hpi⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Om t) hr.pos
  have : NeZero (r : k) := ⟨hrk⟩
  obtain ⟨ζ, hζ⟩ : ∃ z : k, IsPrimitiveRoot z r := HasEnoughRootsOfUnity.prim
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hr.ne_zero
  have hzv : O.valuation (algebraMap K Om (algebraMap k K ζ)) = 1 :=
    (valuation_algebraMap_eq_one_iff_of_comap_eq hOV _).2 (hPlace_valuation_constant_eq_one V hζ0)
  obtain ⟨τ, hτO, hτpi⟩ := exists_algEquiv_stabilizing_mul_root hpar hr (c := 1) (y := pi) (by rw [pow_one]; exact hpi)
    (ζ := algebraMap k K ζ) (by rw [pow_one, ← map_pow, hζ.pow_eq_one, map_one]) hzv
  have hI := inert hK O V hOV τ hτO
  set z := algebraMap K Om (algebraMap k K ζ) with hzdef
  have hpi0 : pi ≠ 0 := by
    rintro rfl
    rw [zero_pow hr.ne_zero] at hpi
    exact htO hpi.symm
  set X := x ^ s with hXdef
  have hX0 : X ≠ 0 := pow_ne_zero _ hx
  set y0 := X / pi ^ M with hyp523
  have hpiM0 : pi ^ M ≠ 0 := zpow_ne_zero _ hpi0
  have hy00 : y0 ≠ 0 := div_ne_zero hX0 hpiM0
  have hw0 : O.valuation (algebraMap K Om t) ^ M ≠ 0 :=
    zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 htO)
  have hvy : O.valuation y0 ^ r = 1 ^ r := by
    have hpw : (O.valuation pi ^ M) ^ r = O.valuation (algebraMap K Om t) ^ M := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← map_pow, hpi]
    rw [one_pow, hyp523, map_div₀, div_pow, hXdef, map_pow, ← pow_mul, mul_comm s r, hxM,
      map_zpow₀, hpw, div_self hw0]
  have hvy1 : O.valuation y0 = 1 := (pow_left_inj₀ zero_le zero_le hr.ne_zero).1 hvy
  have hy0O : y0 ∈ O := (O.valuation_le_one_iff _).1 hvy1.le
  have hPu : O.valuation (τ y0 / y0 - 1) < 1 := by
    refine ratio O hy00 ?_
    rw [hvy1]
    exact hI.2 y0 hy0O
  have hPx : O.valuation ((τ x / x) ^ s - 1) < 1 := one_pow' O (ratio O hx (hin τ hI)) s
  have hXe : X = y0 * pi ^ M := by rw [hyp523, div_mul_cancel₀ _ hpiM0]
  have hτX : τ X = τ y0 * (z ^ M * pi ^ M) := by
    rw [hXe, map_mul, map_zpow₀, hτpi, mul_zpow]
  have hzM : z ^ M = (τ x / x) ^ s * (τ y0 / y0)⁻¹ := by
    have e1 : (τ x / x) ^ s = τ X / X := by rw [hXdef, map_pow, div_pow]
    have hτy0 : τ y0 ≠ 0 := fun h => hy00 ((map_eq_zero_iff τ τ.injective).1 h)
    rw [e1, hτX, hXe]
    field_simp
  have hPz : O.valuation (z ^ M - 1) < 1 := by
    rw [hzM]
    exact one_mul' O hPx (one_inv O hPu)
  have hne : ζ ^ M - 1 ≠ 0 := by
    intro h
    exact hM ((hζ.zpow_eq_one_iff_dvd M).1 (sub_eq_zero.1 h))
  have h1 : O.valuation (algebraMap K Om (algebraMap k K (ζ ^ M - 1))) = 1 :=
    (valuation_algebraMap_eq_one_iff_of_comap_eq hOV _).2 (hPlace_valuation_constant_eq_one V hne)
  rw [map_sub, map_sub, map_one, map_one, map_zpow₀, map_zpow₀, ← hzdef] at h1
  rw [h1] at hPz
  exact lt_irrefl _ hPz

end TameInertiaPrimeToChar
end G
end PadicSections
