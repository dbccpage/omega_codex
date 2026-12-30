import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.FixedPointUniqueness
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.TeichmullerRepresentative
noncomputable section
open Classical
namespace PadicSections.G.TiltFrobeniusLifting
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate

section S
variable {l : ℕ} [hl : Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B}
  {sh : B →*₀ ℂ_[l]} {θ₀ : WittVector l O →+* ℂ_[l]}

theorem bijective_pow_prime_pow_tilt (hT : IsTiltOf O sh θ₀) (f : ℕ) : Function.Bijective fun a : B => a ^ (l ^ f) := by
  have h := hT.perf.iterate f
  rwa [pow_iterate] at h

theorem exists_pow_eq_self_and_sharp_eq (hT : IsTiltOf O sh θ₀) (f : ℕ) (hf : 0 < f) (z : ℂ_[l]) (hz : z ^ (l ^ f) = z) (hz1 : ‖z‖ = 1) :
    ∃ b : O, b ^ (l ^ f) = b ∧ sh (b : B) = z := by
  set ξ : ℕ → ℂ_[l] := fun n => z ^ (l ^ ((f - 1) * n)) with hξ
  have hpow : ∀ m : ℕ, (z ^ m) ^ (l ^ f) = z ^ m := by
    intro m; rw [← pow_mul, mul_comm, pow_mul, hz]
  have hξs : ∀ n, ξ (n + 1) ^ l = ξ n := by
    intro n
    simp only [ξ]
    rw [← pow_mul, ← pow_succ]
    have e : (f - 1) * (n + 1) + 1 = (f - 1) * n + f := by
      have : f - 1 + 1 = f := Nat.sub_add_cancel hf
      nlinarith
    rw [e, pow_add, mul_comm, pow_mul, hz]
  obtain ⟨a, ha, -⟩ := hT.sys ξ hξs
  have ha0 : sh a = z := by
    have := ha 0 a (by simp)
    simpa [ξ] using this
  have haO : a ∈ O := by rw [hT.mem, ha0, hz1]
  have haq : a ^ (l ^ f) = a := by
    obtain ⟨a', ha', hu⟩ := hT.sys ξ hξs
    have h1 : a' = a := (hu a ha).symm
    have h2 : a' = a ^ (l ^ f) := by
      symm; apply hu
      intro n b hb
      obtain ⟨b1, hb1⟩ := (bijective_pow_prime_pow_tilt hT f).2 b
      simp only at hb1
      have hb2 : b1 ^ (l ^ n) = a := by
        apply (bijective_pow_prime_pow_tilt hT f).1
        simp only
        rw [← pow_mul, mul_comm, pow_mul, hb1, hb]
      have := ha n b1 hb2
      rw [← hb1, map_pow, this]
      simp only [ξ]; exact hpow _
    rw [← h2, h1]
  refine ⟨⟨a, haO⟩, Subtype.ext ?_, ha0⟩
  simpa using haq

theorem exist (hT : IsTiltOf O sh θ₀) (k : FinitePadicSubfield l) (f : ℕ) (hf : 0 < f) (c : ℂ_[l]) (hc : c ∈ k.1) (hc1 : ‖c‖ ≤ 1)
    (hq : ‖c ^ (l ^ f) - c‖ < 1) : ∃ b : O, b ^ (l ^ f) = b ∧ ‖sh (b : B) - c‖ < 1 := by
  rcases hc1.lt_or_eq with h | h
  · refine ⟨0, zero_pow (by have := hl.out.pos; positivity), ?_⟩
    simpa using h
  · obtain ⟨z, -, hzq, hcz⟩ := PadicSections.G.TeichmullerRepresentative.teich k f hf c hc h hq
    have hz1 : ‖z‖ = 1 := by
      have e : z = c - (c - z) := by ring
      rw [e, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, h]; exact hcz.ne'),
        norm_neg, h]
      exact max_eq_left hcz.le
    obtain ⟨b, hb, hbz⟩ := exists_pow_eq_self_and_sharp_eq hT f hf z hzq hz1
    refine ⟨b, hb, ?_⟩
    rw [hbz, norm_sub_rev]; exact hcz
end S
end PadicSections.G.TiltFrobeniusLifting
