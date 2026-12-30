import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.KernelInductionStep
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

section S7
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)

theorem exists_eq_uniformizer_sub_teichmuller_mul (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (t : O) (ht : sh t = ϖ)
    (a : D.A) (ha : θ a = 0) : ∃ s : D.A, a = (PeriodRingUniformizer D - te t) * s := by
  have hv := norm_uniformizer_pos_and_lt_one D
  set ξ := PeriodRingUniformizer D - te t with hξ
  have hξR : ((ξ : D.A) : R) = D.al ϖ - te t := by rw [hξ, AddSubgroupClass.coe_sub]; rfl
  have step : ∀ z : {a : D.A // θ (a : R) = 0}, ∃ p : D.A × {a : D.A // θ (a : R) = 0},
      z.1 = -ξ * p.1 + PeriodRingUniformizer D * p.2.1 := by
    intro z
    obtain ⟨x, a', h1, h2⟩ := ker_theta_division_step D te θ hB t ht z.1 z.2
    exact ⟨(x, ⟨a', h2⟩), h1⟩
  choose F hF using step
  let sq : ℕ → {a : D.A // θ (a : R) = 0} := fun n => Nat.rec ⟨a, ha⟩ (fun _ z => (F z).2) n
  have sqs : ∀ n, sq (n + 1) = (F (sq n)).2 := fun n => rfl
  let x : ℕ → D.A := fun n => (F (sq n)).1
  have hrep : ∀ N : ℕ, (a : R) = -(ξ : R) * ∑ n ∈ Finset.range N, D.al ϖ ^ n * (x n : R) + D.al ϖ ^ N * ((sq N).1 : R) := by
    intro N
    induction N with
    | zero => simp [sq]
    | succ N ih =>
      have h1 := congrArg (fun z : D.A => (z : R)) (hF (sq N))
      simp only [AddMemClass.coe_add, MulMemClass.coe_mul, NegMemClass.coe_neg] at h1
      rw [Finset.sum_range_succ, ih, h1, sqs]
      simp only [PeriodRingUniformizer, x]
      ring
  obtain ⟨s, hs⟩ := D.str.2.2 x
  obtain ⟨b0, hb0, e0⟩ := hs 0
  simp at e0
  have hsA : s ∈ D.A := e0 ▸ hb0
  refine ⟨-⟨s, hsA⟩, Subtype.ext ?_⟩
  have hb : ∀ N : ℕ, ‖(a : R) + (ξ : R) * s‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ N := by
    intro N
    obtain ⟨b, hbA, eb⟩ := hs N
    have : (a : R) + (ξ : R) * s = D.al ϖ ^ N * (((ξ * ⟨b, hbA⟩ + (sq N).1 : D.A)) : R) := by
      rw [hrep N, eb]; simp only [AddMemClass.coe_add, MulMemClass.coe_mul]; ring
    rw [this, norm_uniformizer_pow_mul]
    exact mul_le_of_le_one_right (pow_nonneg hv.1.le _) (periodRing_norm_coe_le_one D _)
  have ht0 := tendsto_pow_atTop_nhds_zero_of_lt_one hv.1.le hv.2
  have h0 : ‖(a : R) + (ξ : R) * s‖ ≤ 0 := ge_of_tendsto' ht0 hb
  have h00 : (a : R) + (ξ : R) * s = 0 := norm_le_zero_iff.1 h0
  simp only [MulMemClass.coe_mul, NegMemClass.coe_neg]
  linear_combination h00

theorem sharp_surjective_of_bmaxPeriodRing (D : BmaxPeriodRing O sh k ϖ q R) : ∀ z : ℂ_[l], ∃ b : B, sh b = z := by
  intro z
  obtain ⟨θ₀, T⟩ := D.uf.2.1
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have root : ∀ w : ℂ_[l], ∃ v : ℂ_[l], v ^ l = w := fun w => IsAlgClosed.exists_pow_nat_eq w hl
  choose rt hrt using root
  let r : ℕ → ℂ_[l] := fun n => Nat.rec z (fun _ w => rt w) n
  have hr : ∀ n, r (n + 1) ^ l = r n := fun n => hrt _
  obtain ⟨a, ha, -⟩ := T.sys r hr
  exact ⟨a, ha 0 a (by simp)⟩

theorem norm_teichmuller_le_pow (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (t : O) (ht : sh t = ϖ) :
    ∀ (n : ℕ) (b : O), ‖sh (b : B)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n → ‖((te b : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n := by
  have hv := norm_uniformizer_pos_and_lt_one D
  have hteP : ∀ b, D.pr (te b) = b := fun b => (hB.1 b).1
  obtain ⟨θ₀, T⟩ := D.uf.2.1
  have hsht : ‖sh (t : B)‖ = ‖(ϖ : ℂ_[l])‖ := by rw [ht]
  have ht0 : (t : B) ≠ 0 := by
    intro h; rw [h, map_zero, norm_zero] at hsht; linarith [hv.1]
  have htt : ‖((te t : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
    have := (D.idl (te t) 1).2 (by
      rw [pow_one]; apply Ideal.subset_span
      show ‖sh (D.pr (te t))‖ ≤ _
      rw [hteP, hsht])
    simpa using this
  intro n
  induction n with
  | zero => intro b _; simpa using periodRing_norm_coe_le_one D (te b)
  | succ n ih =>
    intro b hb
    have hc : (b : B) / t ∈ O := by
      rw [T.mem, map_div₀, norm_div, hsht, div_le_one hv.1]
      exact hb.trans (pow_le_of_le_one hv.1.le hv.2.le (by omega))
    have hcn : ‖sh ((⟨_, hc⟩ : O) : B)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n := by
      show ‖sh ((b : B) / t)‖ ≤ _
      rw [map_div₀, norm_div, hsht, div_le_iff₀ hv.1, ← pow_succ]; exact hb
    have hbt : b = t * ⟨_, hc⟩ := Subtype.ext (by simp [mul_div_cancel₀ _ ht0])
    rw [hbt, map_mul, MulMemClass.coe_mul, pow_succ']
    calc _ ≤ ‖((te t : D.A) : R)‖ * ‖((te ⟨_, hc⟩ : D.A) : R)‖ := norm_mul_le _ _
      _ ≤ ‖(ϖ : ℂ_[l])‖ * ‖(ϖ : ℂ_[l])‖ ^ n :=
        mul_le_mul htt (ih _ hcn) (norm_nonneg _) hv.1.le

end S7
end PadicSections.G.HilbertFormsHodgeTate
