import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerDigits.IdealComparison
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerDigits.GaussLemma
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1LoH
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem exists_lt_bound_of_forall_lt (g : ℕ → ℝ) (ρ : ℝ) : ∀ i : ℕ, (∀ j < i, g j < ρ) → ∃ la < ρ, ∀ j < i, g j ≤ la := by
  intro i
  induction i with
  | zero => intro _; exact ⟨ρ - 1, by linarith, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ i ih =>
    intro h
    obtain ⟨la, hla, h1⟩ := ih (fun j hj => h j (by omega))
    refine ⟨max la (g i), max_lt hla (h i (by omega)), fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i with h2 | h2
    · exact (h1 j h2).trans (le_max_left _ _)
    · have : j = i := by omega
      subst this; exact le_max_right _ _

variable (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) {θ : R →+* ℂ_[l]}

theorem uniformiser_pow_mul_norm_pow_lt_norm_pow (hB : D.IsTeichmullerThetaPair te θ) (a : D.A) (ha : (a : R) ≠ 0) (n : ℕ) (hn : 0 < n) :
    ‖(ϖ : ℂ_[l])‖ ^ n * ‖(a : R)‖ ^ n < ‖(a : R) ^ n‖ := by
  have hw0 := norm_uniformiser_pos D
  have hw1 := norm_uniformiser_lt_one D
  have hpos : 0 < ‖(a : R)‖ := norm_pos_iff.2 ha
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hpos hw1
  have hex : ∃ N, ‖(ϖ : ℂ_[l])‖ ^ (N + 1) < ‖(a : R)‖ :=
    ⟨N0, (pow_le_pow_of_le_one hw0.le hw1.le (Nat.le_succ N0)).trans_lt hN0⟩
  obtain ⟨m, hm1, hm2⟩ : ∃ m, ‖(ϖ : ℂ_[l])‖ ^ (m + 1) < ‖(a : R)‖ ∧ ‖(a : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    cases h : Nat.find hex with
    | zero => simpa using periodRing_norm_integral_le_one D a
    | succ m' =>
      have := Nat.find_min hex (m := m') (by omega)
      exact not_lt.1 this
  have hnot : ¬ ∀ j, WeightedDigitNorm D te j a ≤ ‖(ϖ : ℂ_[l])‖ ^ (m + 1) := by
    intro h
    have := (D.idl a (m + 1)).2 (mem_span_pow_of_mem_smallDigitIdeal D te hB _ a h)
    linarith
  simp only [not_forall, not_le] at hnot
  obtain ⟨j0, hj0⟩ := hnot
  have norms_le_uniformBound : ∀ j, m + 1 ≤ j → WeightedDigitNorm D te j a ≤ ‖(ϖ : ℂ_[l])‖ ^ (m + 1) := fun j hj =>
    (weightedDigitNorm_le_uniformiser_pow D te j a).trans (pow_le_pow_of_le_one hw0.le hw1.le hj)
  have hj0m : j0 < m + 1 := by
    by_contra hc
    have := norms_le_uniformBound j0 (not_lt.1 hc)
    linarith
  obtain ⟨j1, -, hmax⟩ := Finset.exists_max_image (Finset.range (m + 1)) (fun j => WeightedDigitNorm D te j a)
    ⟨j0, Finset.mem_range.2 hj0m⟩
  set ρ := WeightedDigitNorm D te j1 a with hρdef
  have hρ : ‖(ϖ : ℂ_[l])‖ ^ (m + 1) < ρ := hj0.trans_le (hmax j0 (Finset.mem_range.2 hj0m))
  have hall : ∀ j, WeightedDigitNorm D te j a ≤ ρ := by
    intro j
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · exact hmax j (Finset.mem_range.2 h)
    · exact (norms_le_uniformBound j h).trans hρ.le
  have hex2 : ∃ j, ρ ≤ WeightedDigitNorm D te j a := ⟨j1, le_rfl⟩
  have hpf : IsFirstMaxWeightedDigit D te a (Nat.find hex2) ρ := by
    refine ⟨(pow_nonneg hw0.le _).trans_lt hρ, exists_lt_bound_of_forall_lt _ ρ _ (fun j hj => lt_of_not_ge (Nat.find_min hex2 hj)),
      le_antisymm (hall _) (Nat.find_spec hex2), hall⟩
  have hpn := (isFirstMaxWeightedDigit_pow D te hB hpf n).2.2.1
  have hlt : ‖(ϖ : ℂ_[l])‖ ^ (n * (m + 1)) < ‖(a : R) ^ n‖ := by
    by_contra hc
    rw [not_lt] at hc
    have hc' : ‖((a ^ n : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n * (m + 1)) := by simpa using hc
    have h1 := span_pow_le_smallDigitIdeal D te hB _ ((D.idl (a ^ n) _).1 hc') (n * Nat.find hex2)
    rw [hpn] at h1
    have h2 : (‖(ϖ : ℂ_[l])‖ ^ (m + 1)) ^ n < ρ ^ n := pow_lt_pow_left₀ hρ (pow_nonneg hw0.le _) hn.ne'
    rw [← pow_mul, mul_comm (m + 1) n] at h2
    linarith
  calc ‖(ϖ : ℂ_[l])‖ ^ n * ‖(a : R)‖ ^ n ≤ ‖(ϖ : ℂ_[l])‖ ^ n * (‖(ϖ : ℂ_[l])‖ ^ m) ^ n := by gcongr
    _ = ‖(ϖ : ℂ_[l])‖ ^ (n * (m + 1)) := by ring
    _ < _ := hlt
end P1LoH
end PadicSections.G.LocalCurveModels
