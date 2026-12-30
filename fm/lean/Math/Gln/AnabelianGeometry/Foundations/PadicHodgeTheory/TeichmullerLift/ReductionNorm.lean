import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.Statement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingNorm.TiltUltrametric
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.TeichmullerNormBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3cA
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem witt_eq_teichmuller_digit_add_mul_prime (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (x : WittVector l O) :
    ∃ y : WittVector l O, x = WittVector.teichmuller l (x.coeff 0) + y * (l : WittVector l O) := by
  obtain ⟨θ₀, T⟩ := D.uf.2.1
  have : CharP O l := (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).2 (natCast_prime_tiltIntegers_eq_zero D)
  have root : ∀ a : O, ∃ c : O, c ^ l = a := by
    intro a
    obtain ⟨c, hc⟩ := T.perf.2 (a : B)
    have hc' : c ^ l = (a : B) := hc
    have hcO : c ∈ O := by
      rw [T.mem]
      have h1 : ‖sh c‖ ^ l ≤ 1 := by rw [← norm_pow, ← map_pow, hc']; exact (T.mem a).1 a.2
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : l.Prime).ne_zero).1 h1
    exact ⟨⟨c, hcO⟩, Subtype.ext (by simpa using hc')⟩
  set z := x - WittVector.teichmuller l (x.coeff 0) with hz
  have hz0 : ∀ i < 1, z.coeff i = 0 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    have h := map_sub (WittVector.constantCoeff (p := l) (R := O)) x (WittVector.teichmuller l (x.coeff 0))
    simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self] at h
    rw [hz]; exact h
  have hv : z = WittVector.verschiebung (z.shift 1) := by
    simpa using WittVector.eq_iterate_verschiebung hz0
  set w : WittVector l O := WittVector.mk l (fun i => (root ((z.shift 1).coeff i)).choose) with hw
  have hf : WittVector.frobenius w = z.shift 1 := by
    refine WittVector.ext (fun n => ?_)
    rw [WittVector.coeff_frobenius_charP]
    exact (root ((z.shift 1).coeff n)).choose_spec
  refine ⟨w, ?_⟩
  rw [← WittVector.verschiebung_frobenius, hf, ← hv, hz]
  ring

theorem norm_sharp_pr_le_of_norm_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (t : O)
    (ht : sh t = ϖ) (a : D.A) (n : ℕ) (ha : ‖(a : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n) :
    ‖sh (D.pr a : B)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n := by
  obtain ⟨θ₀, T⟩ := D.uf.2.1
  have hI := (D.idl a n).1 ha
  rw [HilbertFormsHodgeTate.span_eq_span_pair_uniformizer_sub_teichmuller D te θ hB t ht] at hI
  have hm := Ideal.mem_map_of_mem D.pr hI
  rw [Ideal.map_pow] at hm
  have hle : Ideal.map D.pr (Ideal.span {HilbertFormsHodgeTate.PeriodRingUniformizer D, HilbertFormsHodgeTate.PeriodRingUniformizer D - te t}) ≤ Ideal.span {t} := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · simp [HilbertFormsHodgeTate.pr_periodRingUniformizer]
    · simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, HilbertFormsHodgeTate.pr_periodRingUniformizer, (hB.1 t).1, zero_sub]
      exact (Ideal.neg_mem_iff _).2 (Ideal.mem_span_singleton_self t)
  have hpow : ∀ m : ℕ, Ideal.map D.pr (Ideal.span {HilbertFormsHodgeTate.PeriodRingUniformizer D, HilbertFormsHodgeTate.PeriodRingUniformizer D - te t}) ^ m ≤
      Ideal.span {t} ^ m := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hle
  have h2 := hpow n hm
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h2
  obtain ⟨d, hd⟩ := h2
  rw [← hd]
  have hd1 : ‖sh (d : B)‖ ≤ 1 := (T.mem d).1 d.2
  have e : (((d * t ^ n : O)) : B) = (d : B) * (t : B) ^ n := by push_cast; ring
  rw [e, map_mul, map_pow, norm_mul, norm_pow, ht]
  have h0 : 0 ≤ ‖(ϖ : ℂ_[l])‖ ^ n := pow_nonneg (norm_nonneg _) n
  calc ‖sh (d : B)‖ * ‖(ϖ : ℂ_[l])‖ ^ n ≤ 1 * ‖(ϖ : ℂ_[l])‖ ^ n := mul_le_mul_of_nonneg_right hd1 h0
    _ = _ := one_mul _

end P3cA
end PadicSections.G.LocalCurveModels
