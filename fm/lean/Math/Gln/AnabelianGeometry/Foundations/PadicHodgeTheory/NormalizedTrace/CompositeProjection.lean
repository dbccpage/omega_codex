import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.PrimitiveRoot
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

def normalizedTraceComposite : ℕ → ℕ → ℂ_[l] → ℂ_[l]
  | _, 0, x => x
  | N, j + 1, x => normalizedTraceStep N (chosenPrimitiveRoot l N) (normalizedTraceComposite (N + 1) j x)

def normalizedTraceProps (ν : ℕ) (γ : Au l) (N j : ℕ) : Prop :=
  (∀ x ∈ PadicCyclotomicLayer l (N + j), normalizedTraceComposite N j x ∈ PadicCyclotomicLayer l N) ∧
  (∀ x ∈ PadicCyclotomicLayer l N, normalizedTraceComposite N j x = x) ∧
  (∀ x y c, x ∈ PadicCyclotomicLayer l (N + j) → y ∈ PadicCyclotomicLayer l (N + j) → c ∈ PadicCyclotomicLayer l N →
    normalizedTraceComposite N j (c * x + y) = c * normalizedTraceComposite N j x + normalizedTraceComposite N j y) ∧
  (∀ x ∈ PadicCyclotomicLayer l (N + j), normalizedTraceComposite N j (γ x) = γ (normalizedTraceComposite N j x)) ∧
  (∀ x ∈ PadicCyclotomicLayer l (N + j), ‖chosenPrimitiveRoot l N - 1‖ ^ l * ‖normalizedTraceComposite N j x‖ ≤ ‖x‖) ∧
  (∀ x ∈ PadicCyclotomicLayer l (N + j), ‖chosenPrimitiveRoot l N - 1‖ ^ (l + l ^ ν) * ‖x - normalizedTraceComposite N j x‖ ≤ ‖γ x - x‖)

section
variable (hG1 : G1) (ν : ℕ) (hν : 2 ≤ ν) (γ : Au l) (hγ : Iso γ) (hc : ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹)
include hG1 hν hγ hc

theorem normalizedTraceProps_zero (N : ℕ) : normalizedTraceProps ν γ N 0 := by
  obtain ⟨h0, h1⟩ := chosenPrimitiveRoot_bd hG1 (l := l) N
  refine ⟨fun x hx => by show x ∈ PadicCyclotomicLayer l N; simpa using hx, fun x _ => rfl, fun x y c _ _ _ => rfl, fun x _ => rfl,
    fun x _ => ?_, fun x _ => ?_⟩
  · simp only [normalizedTraceComposite]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0.le h1.le)
  · simp only [normalizedTraceComposite, sub_self, norm_zero, mul_zero]; exact norm_nonneg _

theorem normalizedTraceProps_succ (N j : ℕ) (hN : ν ≤ N) (ih : normalizedTraceProps ν γ (N + 1) j) :
    normalizedTraceProps ν γ N (j + 1) := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
  have hz := chosenPrimitiveRoot_spec (l := l) N
  have hN1 : 1 ≤ N := by omega
  have hrel := chosenPrimitiveRoot_rel hG1 (l := l) N
  have hle := chosenPrimitiveRoot_le hG1 (l := l) N
  obtain ⟨h0, h1⟩ := chosenPrimitiveRoot_bd hG1 (l := l) N
  have e : N + (j + 1) = N + 1 + j := by omega
  have hmono : PadicCyclotomicLayer l (N + 1) ≤ PadicCyclotomicLayer l (N + 1 + j) := cyclotomicLayer_mono (by omega)
  have hmono0 : PadicCyclotomicLayer l N ≤ PadicCyclotomicLayer l (N + 1) := cyclotomicLayer_mono (by omega)
  have hR : ∀ x, normalizedTraceComposite N (j + 1) x = normalizedTraceStep N (chosenPrimitiveRoot l N) (normalizedTraceComposite (N + 1) j x) :=
    fun x => rfl
  have hsub : ∀ x ∈ PadicCyclotomicLayer l (N + 1 + j), normalizedTraceComposite (N + 1) j (γ x - x) =
      γ (normalizedTraceComposite (N + 1) j x) - normalizedTraceComposite (N + 1) j x := by
    intro x hx
    have := i3 x (γ x) (-1) hx (T3a_stab γ hγ _ x hx) (neg_mem (one_mem _))
    rw [show -1 * x + γ x = γ x - x by ring, i4 x hx] at this
    rw [this]; ring
  have hsplit : ∀ n : ℕ, ‖chosenPrimitiveRoot l N - 1‖ ^ (n + 1) = ‖chosenPrimitiveRoot l N - 1‖ * ‖chosenPrimitiveRoot l N - 1‖ ^ n :=
    fun n => pow_succ' _ n
  unfold normalizedTraceProps
  rw [e]
  refine ⟨fun x _ => ?_, fun x hx => ?_, fun x y c hx hy hc' => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hR]; exact normalizedTraceStep_mem _ _ _
  · rw [hR, i2 x (hmono0 hx)]; exact normalizedTraceStep_self hG1 N hN1 _ hz hx
  · rw [hR, hR, hR, i3 x y c hx hy (hmono0 hc')]
    exact normalizedTraceStep_lin hG1 N hN1 _ hz (i1 x hx) (i1 y hy) hc'
  · rw [hR, hR, i4 x hx]
    exact normalizedTraceStep_gam hG1 ν N hν hN γ hγ hc _ hz (i1 x hx)
  · rw [hR]
    have hP := normalizedTraceStep_bd hG1 N hN1 _ hz (i1 x hx)
    have h5 := i5 x hx
    rw [hrel] at h5
    have hl : l = (l - 1) + 1 := by have := (Fact.out : l.Prime).one_lt; omega
    calc ‖chosenPrimitiveRoot l N - 1‖ ^ l * ‖normalizedTraceStep N (chosenPrimitiveRoot l N) (normalizedTraceComposite (N + 1) j x)‖
        = ‖chosenPrimitiveRoot l N - 1‖ * (‖chosenPrimitiveRoot l N - 1‖ ^ (l - 1) *
            ‖normalizedTraceStep N (chosenPrimitiveRoot l N) (normalizedTraceComposite (N + 1) j x)‖) := by
          have hpow : ‖chosenPrimitiveRoot l N - 1‖ ^ l = ‖chosenPrimitiveRoot l N - 1‖ * ‖chosenPrimitiveRoot l N - 1‖ ^ (l - 1) := by
            rw [← pow_succ']; congr 1
          rw [hpow]; ring
      _ ≤ ‖chosenPrimitiveRoot l N - 1‖ * ‖normalizedTraceComposite (N + 1) j x‖ := mul_le_mul_of_nonneg_left hP h0.le
      _ ≤ ‖x‖ := h5
  · rw [hR]
    set r := normalizedTraceComposite (N + 1) j x with hr
    have hrm : r ∈ PadicCyclotomicLayer l (N + 1) := i1 x hx
    have hm := norm_sub_normalizedTraceStep_le hG1 ν N hν hN γ hγ hc _ hz hrm
    have h5 := i5 (γ x - x) (sub_mem (T3a_stab γ hγ _ x hx) hx)
    rw [hrel, hsub x hx] at h5
    have h6 := i6 x hx
    set q := ‖chosenPrimitiveRoot l N - 1‖ with hq
    have hA : q ^ (l + l ^ ν) * ‖x - r‖ ≤ ‖γ x - x‖ := by
      refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le hle _) (norm_nonneg _)) h6
    have hl : l + l ^ ν = (l - 1 + l ^ ν) + 1 := by have := (Fact.out : l.Prime).one_lt; omega
    have hB : q ^ (l + l ^ ν) * ‖r - normalizedTraceStep N (chosenPrimitiveRoot l N) r‖ ≤ ‖γ x - x‖ := by
      rw [hl, hsplit, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left hm h0.le) h5
    have e2 : x - normalizedTraceStep N (chosenPrimitiveRoot l N) r = (x - r) + (r - normalizedTraceStep N (chosenPrimitiveRoot l N) r) := by ring
    rw [e2]
    refine le_trans (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) (by positivity)) ?_
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le hA hB

theorem normalizedTraceProps_all (j : ℕ) : ∀ N, ν ≤ N → normalizedTraceProps ν γ N j := by
  induction j with
  | zero => exact fun N _ => normalizedTraceProps_zero hG1 ν hν γ hγ hc N
  | succ j ih => exact fun N hN => normalizedTraceProps_succ hG1 ν hν γ hγ hc N j hN (ih (N + 1) (by omega))

end

end PadicSections.G.SectionDatumSenTheory
