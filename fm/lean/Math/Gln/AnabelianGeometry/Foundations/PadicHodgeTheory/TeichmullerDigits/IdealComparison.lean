import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerDigits.DigitIdeal
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1LoE
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]
variable (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) {θ : R →+* ℂ_[l]}

theorem span_pow_le_smallDigitIdeal (hB : D.IsTeichmullerThetaPair te θ) (N : ℕ) :
    Ideal.span {b : D.A | ‖sh (D.pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖} ^ N ≤ SmallDigitIdeal D te hB N := by
  have hw0 := norm_uniformiser_pos D
  have hw1 := norm_uniformiser_lt_one D
  have h1 : Ideal.span {b : D.A | ‖sh (D.pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖} ≤ SmallDigitIdeal D te hB 1 := by
    rw [Ideal.span_le]
    intro b hb j
    rcases j with _ | j
    · rw [weightedDigitNorm_index_zero, pow_one]; exact hb
    · exact (weightedDigitNorm_le_uniformiser_pow D te _ b).trans (by rw [pow_one]; exact pow_le_of_le_one hw0.le hw1.le (by omega))
  induction N with
  | zero =>
    intro x _ j
    rw [pow_zero]; exact weightedDigitNorm_le_one D te j x
  | succ N ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono ih h1).trans ?_
    rw [Ideal.mul_le]
    intro r hr s hs j
    have := initialDigitsBoundedBy_mul D te hB j _ _ r s (fun j' _ => hr j') (fun j' _ => hs j') j le_rfl
    rwa [pow_one, ← pow_succ] at this

theorem mem_span_pow_of_mem_smallDigitIdeal (hB : D.IsTeichmullerThetaPair te θ) : ∀ (N : ℕ) (x : D.A), x ∈ SmallDigitIdeal D te hB N →
    x ∈ Ideal.span {b : D.A | ‖sh (D.pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖} ^ N := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  obtain ⟨t, ht⟩ := PadicSections.G.ThetaNormBound.ex_t hT D.uf.1
  have hw0 := norm_uniformiser_pos D
  have hnt : ‖sh (t : B)‖ = ‖(ϖ : ℂ_[l])‖ := by rw [ht]
  have ht0 : (t : B) ≠ 0 := by
    intro h; rw [h, map_zero, norm_zero] at hnt; exact hw0.ne hnt
  set I := Ideal.span {b : D.A | ‖sh (D.pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖} with hI
  have htI : te t ∈ I := Ideal.subset_span (by
    show ‖sh (D.pr (te t) : B)‖ ≤ _
    rw [(hB.1 t).1, hnt])
  have hPI : IntegralUniformiser D ∈ I := Ideal.subset_span (by
    show ‖sh (D.pr (IntegralUniformiser D) : B)‖ ≤ _
    rw [pr_integralUniformiser]; simp)
  intro N
  induction N with
  | zero => intro x _; simp
  | succ N ih =>
    intro x hx
    rw [eq_teichmuller_add_uniformiser_mul_digitRemainder D te hB x]
    apply Ideal.add_mem
    · have hb : ‖sh (D.pr x : B)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (N + 1) := by
        have := hx 0; rwa [weightedDigitNorm_index_zero] at this
      have hm : (D.pr x : B) / (t : B) ^ (N + 1) ∈ O := by
        rw [hT.mem, map_div₀, norm_div, map_pow, norm_pow, hnt]
        exact div_le_one_of_le₀ hb (by positivity)
      have e : D.pr x = t ^ (N + 1) * ⟨_, hm⟩ := by
        apply Subtype.ext
        show (D.pr x : B) = (t : B) ^ (N + 1) * ((D.pr x : B) / (t : B) ^ (N + 1))
        rw [mul_div_cancel₀ _ (pow_ne_zero _ ht0)]
      rw [e, map_mul, map_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow htI _)
    · rw [pow_succ']
      apply Ideal.mul_mem_mul hPI
      apply ih
      intro j
      have := hx (j + 1)
      rw [weightedDigitNorm_succ, pow_succ'] at this
      exact le_of_mul_le_mul_left this hw0
end P1LoE
end PadicSections.G.LocalCurveModels
