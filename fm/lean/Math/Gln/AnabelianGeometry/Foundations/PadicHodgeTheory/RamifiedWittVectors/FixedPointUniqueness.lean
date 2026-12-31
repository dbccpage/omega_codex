import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.WittVectorsStrict
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.Uniformizer
noncomputable section
open Classical
namespace PadicSections.G.SharpMapEstimates
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate

section S
variable {l : ℕ} [hl : Fact l.Prime] {B : Type} [Field B] [CharP B l] {O : ValuationSubring B}
  {sh : B →*₀ ℂ_[l]} {θ₀ : WittVector l O →+* ℂ_[l]}

theorem norm_sharp_add_sub_le (hT : IsTiltOf O sh θ₀) (x y : O) : ‖sh ((x + y : O) : B) - (sh x + sh y)‖ ≤ (l : ℝ)⁻¹ := by
  have := PadicSections.G.TiltIntegersPerfect.valuationSubring_charP₂ (l := l) O
  have := PadicSections.G.TiltIntegersPerfect.valuationSubring_perfectRing O sh hT.mem hT.perf
  set d := WittVector.teichmuller l (x + y) - (WittVector.teichmuller l x + WittVector.teichmuller l y)
  have hd : WittVector.constantCoeff d = 0 := by
    simp only [d, map_sub, map_add]
    have e1 : ∀ a : O, WittVector.constantCoeff (WittVector.teichmuller l a) = a :=
      fun a => WittVector.teichmuller_coeff_zero l a
    rw [e1, e1, e1]; ring
  obtain ⟨b, hb⟩ := (PadicSections.G.WittVectorAdicCompleteness.wittVector_constantCoeff_eq_zero_iff d).1 hd
  have hθ : θ₀ d = sh ((x + y : O) : B) - (sh x + sh y) := by
    simp only [d, map_sub, map_add, hT.th.1]
  rw [← hθ, hb, map_mul, map_natCast, norm_mul, PadicSections.G.LocalFieldUniformizer.padicComplex_norm_prime₁₅]
  have := hT.th.2 b
  have h0 : (0 : ℝ) ≤ (l : ℝ)⁻¹ := by positivity
  nlinarith [norm_nonneg (θ₀ b)]

omit [CharP B l] in
theorem norm_sharp_le_one (hT : IsTiltOf O sh θ₀) (x : O) : ‖sh (x : B)‖ ≤ 1 := (hT.mem x).1 x.2

omit [CharP B l] in
theorem sh_ne (x : B) (hx : x ≠ 0) : sh x ≠ 0 := by
  intro h
  have : sh x * sh x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  rw [h, zero_mul] at this; exact zero_ne_one this

theorem uniq (hT : IsTiltOf O sh θ₀) (f : ℕ) (hf : 0 < f) (b b' : O) (hb : b ^ (l ^ f) = b) (hb' : b' ^ (l ^ f) = b')
    (c : ℂ_[l]) (h1 : ‖sh (b : B) - c‖ < 1) (h2 : ‖sh (b' : B) - c‖ < 1) : b = b' := by
  have := PadicSections.G.TiltIntegersPerfect.valuationSubring_charP₂ (l := l) O
  set d := b - b'
  have hdq : d ^ (l ^ f) = d := by
    simp only [d]; rw [sub_pow_char_pow, hb, hb']
  have hsum : b = d + b' := by simp [d]
  have hs := norm_sharp_add_sub_le hT d b'
  rw [← hsum] at hs
  have hl1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.out.one_lt)
  have hdn : ‖sh (d : B)‖ < 1 := by
    have e : sh (d : B) = -(sh (b : B) - (sh d + sh b')) + (sh (b : B) - c) - (sh (b' : B) - c) := by ring
    rw [e]
    rw [sub_eq_add_neg]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt (by rw [norm_neg]; exact lt_of_le_of_lt hs hl1) h1)
    · rw [norm_neg]; exact h2
  have hdq' : ‖sh (d : B)‖ ^ (l ^ f) = ‖sh (d : B)‖ := by
    rw [← norm_pow, ← map_pow]
    congr 2
    have h := congrArg Subtype.val hdq
    push_cast at h
    exact h
  by_contra hne
  have hd0 : (d : B) ≠ 0 := by
    intro h; apply hne
    have : d = 0 := Subtype.ext h
    exact sub_eq_zero.1 this
  have hpos : 0 < ‖sh (d : B)‖ := norm_pos_iff.2 (sh_ne _ hd0)
  have hq2 : 2 ≤ l ^ f := by
    calc 2 ≤ l := hl.out.two_le
      _ = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ f := Nat.pow_le_pow_right hl.out.pos hf
  have : ‖sh (d : B)‖ ^ (l ^ f) < ‖sh (d : B)‖ ^ 1 :=
    pow_lt_pow_right_of_lt_one₀ hpos hdn (by omega)
  rw [hdq', pow_one] at this
  exact lt_irrefl _ this
end S
end PadicSections.G.SharpMapEstimates
