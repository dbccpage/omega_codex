import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.PowerBasis
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.Z

theorem BSplitE4_rep {p l : ℕ} {k F E : Type} [Field k] [IsAlgClosed k] [CharP k p]
    [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (hF : IsFunField k F) (hE : IsFunField k E)
    (c : KummerCyclicCover (k := k) (F := F) l E) (ω : KaehlerDifferential k E) :
    ∃ θ : ℕ → KaehlerDifferential k F, ω = ∑ i ∈ Finset.range l, c.y ^ i • pull E (θ i) := by
  have hDA := placesDiscreteImplication_holds.{0} p (placeHasTranscendentalUnconditional_holds.{0} p) (finiteOverTranscendentalUnconditional_holds.{0} p)
    (valueCosetsBoundUnconditional_holds.{0} p) (discreteOfCosetBoundUnconditional_holds.{0} p)
  have hPl := OCaInPlaceLOf_pf.{0} p hDA
  have hFr := frobeniusUniformizerPowersSpanImplication_holds.{0} p (frobeniusRankLeImplication_holds.{0} p (finiteOverTranscendentalUnconditional_holds.{0} p))
    (frobeniusNonPowerPowersIndepUnconditional_holds.{0} p) (uniformizerNotQthPowerUnconditional_holds.{0} p)
  have hSp := formsSpannedByDUniformizerImplication_holds.{0} p hFr
  have hDU := frobeniusCoeffUniqueImplication_holds.{0} p (frobeniusTermOrderGeImplication_holds.{0} p (valueZPowUniformizerImplication_holds.{0} p hDA))
    (infiniteOrderEqZeroImplication_holds.{0} p (valueZPowUniformizerImplication_holds.{0} p hDA))
  have hDt := dUniformizerNeZeroImplication_holds.{0} p hFr hDU
  have hSep := formPullbackInjCoprimeDegImplication_holds.{0} p (separableOfCoprimeDegreeUnconditional_holds.{0} p) (formPullbackInjSeparableUnconditional_holds.{0} p)
  have hcop : l.Coprime p := (Nat.coprime_primes hl hp).2 hlp
  obtain ⟨V, t, ht⟩ := hPl k F hp hF
  obtain ⟨W, t', ht'⟩ := hPl k E hp hE
  have hinj := hSep k F E hp hF hE l hl.pos hcop c.deg
  have hP : pull E (dd (k := k) t) ≠ 0 := by
    intro h0
    apply hDt k F hp hF V t ht
    apply hinj
    rw [h0, map_zero]
  obtain ⟨h, hh⟩ := hSp k E hp hE W t' ht' ω
  obtain ⟨h0, hh0⟩ := hSp k E hp hE W t' ht' (pull E (dd (k := k) t))
  have h00 : h0 ≠ 0 := by rintro rfl; rw [zero_smul] at hh0; exact hP hh0
  have hω : ω = (h * h0⁻¹) • pull E (dd (k := k) t) := by
    rw [hh, hh0, smul_smul, mul_assoc, inv_mul_cancel₀ h00, mul_one]
  obtain ⟨a, ha⟩ := exists_eq_sum_pow_mul_cyclicCover hl.pos c (h * h0⁻¹)
  refine ⟨fun i => a i • dd (k := k) t, ?_⟩
  rw [hω, ha, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, ← algebraMap_smul E (a i), smul_smul]

end G
end PadicSections
