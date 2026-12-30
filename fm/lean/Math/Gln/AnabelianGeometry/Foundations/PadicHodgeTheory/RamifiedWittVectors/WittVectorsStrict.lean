import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.StrictRing
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.WittVectorsComplete
noncomputable section
open Classical
namespace PadicSections.G.TiltIntegersPerfect
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions PadicSections.G.StrictRing

theorem valuationSubring_charP₂ {l : ℕ} {B : Type} [Field B] [CharP B l] (O : ValuationSubring B) : CharP O l := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff B l n]
  constructor
  · intro h; have := congrArg (fun x : O => (x : B)) h; simpa using this
  · intro h; apply Subtype.ext; simpa using h

theorem valuationSubring_perfectRing {l : ℕ} [hl : Fact l.Prime] {B : Type} [Field B] [CharP B l] {C : Type} [NormedField C]
    (O : ValuationSubring B) [CharP O l] (sh : B →*₀ C) (hmem : ∀ a, a ∈ O ↔ ‖sh a‖ ≤ 1)
    (hperf : Function.Bijective fun a : B => a ^ l) : PerfectRing O l := by
  refine PerfectRing.ofSurjective O l ?_
  intro a
  obtain ⟨b, hb⟩ := hperf.2 (a : B)
  have hb' : b ^ l = (a : B) := hb
  have hbO : b ∈ O := by
    rw [hmem]
    have ha := (hmem a).1 a.2
    rw [← hb', map_pow, norm_pow] at ha
    by_contra hc
    push Not at hc
    have : 1 < ‖sh b‖ ^ l := one_lt_pow₀ hc hl.out.ne_zero
    linarith
  refine ⟨⟨b, hbO⟩, ?_⟩
  apply Subtype.ext
  show (b ^ l : B) = a
  exact hb'

theorem wf_of : WittVectorIsStrictRing := by
  intro l _ B _ _ O sh θ₀ hT
  have := valuationSubring_charP₂ (l := l) O
  have := valuationSubring_perfectRing O sh hT.mem hT.perf
  refine ⟨WittVector.constantCoeff, WittVector.teichmuller l, ⟨?_, hT.th.2, PadicSections.G.WittVectorAdicCompleteness.wittVector_constantCoeff_eq_zero_iff,
    PadicSections.G.WittVectorAdicCompleteness.witt_eq_zero_of_p_mul_eq_zero, PadicSections.G.WittVectorAdicCompleteness.wittVector_eq_zero_of_forall_pow_dvd, PadicSections.G.WittVectorAdicCompleteness.witt_exists_adic_sum, ?_⟩⟩
  · intro b
    refine ⟨?_, hT.th.1 b⟩
    exact WittVector.teichmuller_coeff_zero l b
  · intro g
    refine ⟨WittVector.map g, fun a => ?_, fun b => ?_⟩
    · show (WittVector.map g a).coeff 0 = g (a.coeff 0)
      rw [WittVector.map_coeff]
    · exact WittVector.map_teichmuller (p := l) g b
end PadicSections.G.TiltIntegersPerfect
