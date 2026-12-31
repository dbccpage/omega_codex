import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.GenericallyReduced
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V PadicSections.O PadicSections.Z

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem dd_of_laurent_expansion [IsAlgClosed k] (hF : IsFunField k L) {V : HPlace k L} {t : L}
    {φ : L →ₐ[k] LaurentSeries k} (hφ : IsLaurentExpansionAt V t φ) : O.dd (k := k) t ≠ 0 := by
  intro h0
  have hrank := (PadicSections.V.CBaseT_base k L hF).2.2.2.2.2.2
  have hall : ∀ ω : KaehlerDifferential k L, ω = 0 := by
    intro ω
    have hω : ω ∈ Submodule.span L (Set.range (KaehlerDifferential.D k L)) := by
      rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
    have hle : Submodule.span L (Set.range (KaehlerDifferential.D k L)) ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro _ ⟨f, rfl⟩
      obtain ⟨u, hu, -⟩ := laurentExpansion_auxiliary_holds k L hF V t φ hφ f
      change O.dd (k := k) f ∈ (⊥ : Submodule L (KaehlerDifferential k L))
      rw [hu, h0, smul_zero]
      exact Submodule.zero_mem _
    simpa using hle hω
  have : Subsingleton (KaehlerDifferential k L) := ⟨fun a b => by rw [hall a, hall b]⟩
  rw [Module.finrank_zero_of_subsingleton] at hrank
  exact zero_ne_one hrank

theorem differential_ne_zero_of_nonconstant_charZero [IsAlgClosed k] [CharZero k] (hF : IsFunField k L) {h : L}
    (hh : IsNonconstantFunction k h) : O.dd (k := k) h ≠ 0 := by
  intro hd
  have hB := functionFieldDivisorFacts_of hF
  obtain ⟨V⟩ := hB.ne
  obtain ⟨t, ht⟩ := hB.unif V
  obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k L hF V t ht
  obtain ⟨u, hu, hc⟩ := laurentExpansion_auxiliary_holds k L hF V t φ hφ h
  have hu0 : u = 0 := by
    have : u • O.dd (k := k) t = 0 := by rw [← hu]; exact hd
    exact (smul_eq_zero.1 this).resolve_right (dd_of_laurent_expansion hF hφ)
  have hcoef : ∀ m : ℤ, m ≠ 0 → (φ h).coeff m = 0 := by
    intro m hm
    have := hc (m - 1)
    rw [hu0, map_zero, HahnSeries.coeff_zero, sub_add_cancel] at this
    have hm' : ((m : ℤ) : k) ≠ 0 := Int.cast_ne_zero.2 hm
    exact (mul_eq_zero.1 this.symm).resolve_left hm'
  apply hh
  refine ⟨(φ h).coeff 0, ?_⟩
  have hinj : Function.Injective φ := φ.toRingHom.injective
  apply hinj
  ext n
  rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  by_cases hn : n = 0
  · subst hn; rw [HahnSeries.coeff_single_same]
  · rw [HahnSeries.coeff_single_of_ne hn, hcoef n hn]

theorem exists_pow_ringChar_of_differential_eq_zero [IsAlgClosed k] (hF : IsFunField k L) (hq0 : ringChar k ≠ 0) {h : L}
    (hd : O.dd (k := k) h = 0) : ∃ u : L, h = u ^ ringChar k := by
  set q := ringChar k with hqdef
  have : CharP k q := ringChar.charP k
  have hq : q.Prime := (CharP.char_is_prime_or_zero k q).resolve_right hq0
  have hFA := finiteOverTranscendentalUnconditional_holds.{0} q
  have hDA := placesDiscreteImplication_holds.{0} q (placeHasTranscendentalUnconditional_holds.{0} q) hFA (valueCosetsBoundUnconditional_holds.{0} q)
    (discreteOfCosetBoundUnconditional_holds.{0} q)
  have hFr := frobeniusUniformizerPowersSpanImplication_holds.{0} q (frobeniusRankLeImplication_holds.{0} q hFA) (frobeniusNonPowerPowersIndepUnconditional_holds.{0} q)
    (uniformizerNotQthPowerUnconditional_holds.{0} q)
  have hDi := valueZPowUniformizerImplication_holds.{0} q hDA
  have hM := frobeniusTermOrderGeImplication_holds.{0} q hDi
  have hZ := infiniteOrderEqZeroImplication_holds.{0} q hDi
  have hDU := frobeniusCoeffUniqueImplication_holds.{0} q hM hZ
  have hS1 := formsSpannedByDUniformizerImplication_holds.{0} q hFr
  have hDt := dUniformizerNeZeroImplication_holds.{0} q hFr hDU
  have hDE := qthPowerOfDEqZeroImplication_holds.{0} q hFr hDU hDt hS1
  have hB := functionFieldDivisorFacts_of hF
  obtain ⟨V⟩ := hB.ne
  obtain ⟨t, ht⟩ := hB.unif V
  exact hDE k L hq hF V t ht h hd

end G
end PadicSections
