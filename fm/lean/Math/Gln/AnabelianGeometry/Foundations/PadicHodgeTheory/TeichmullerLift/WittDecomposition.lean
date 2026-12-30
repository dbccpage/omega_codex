import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.Statement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingNorm.TiltUltrametric
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3dA
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem tiltIntegers_charP (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : CharP O l :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).2 (natCast_prime_tiltIntegers_eq_zero D)

theorem tiltIntegers_perfectRing (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : PerfectRing O l := by
  have := tiltIntegers_charP D
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  refine ⟨⟨fun a b h => ?_, fun a => ?_⟩⟩
  · have := frobenius_inj O l
    exact this h
  · obtain ⟨b, hb⟩ := hT.perf.2 (a : B)
    have hbO : b ∈ O := by
      rw [hT.mem]
      have h1 : ‖sh b‖ ^ l ≤ 1 := by
        rw [← norm_pow, ← map_pow]
        simp only at hb
        rw [hb]; exact (hT.mem _).1 a.2
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : l.Prime).ne_zero).1 h1
    exact ⟨⟨b, hbO⟩, Subtype.ext (by simpa using hb)⟩

theorem exists_witt_eq_teichmuller_add_mul_prime (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (x : WittVector l O) :
    ∃ w : WittVector l O, x = WittVector.teichmuller l (x.coeff 0) + w * (l : WittVector l O) := by
  have := tiltIntegers_charP D
  have := tiltIntegers_perfectRing D
  set u := x - WittVector.teichmuller l (x.coeff 0) with hu
  have h0 : ∀ i < 1, u.coeff i = 0 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    have := map_sub (WittVector.constantCoeff (p := l) (R := O)) x (WittVector.teichmuller l (x.coeff 0))
    simp only [WittVector.constantCoeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      WittVector.teichmuller_coeff_zero, sub_self] at this
    exact this
  obtain ⟨w, hw⟩ := (WittVector.frobenius_bijective l O).2 (u.shift 1)
  refine ⟨w, ?_⟩
  have e1 : u = WittVector.verschiebung (u.shift 1) := by
    simpa using WittVector.eq_iterate_verschiebung h0
  rw [← hw, WittVector.verschiebung_frobenius] at e1
  rw [← e1, hu]; ring
end P3dA
end PadicSections.G.LocalCurveModels
