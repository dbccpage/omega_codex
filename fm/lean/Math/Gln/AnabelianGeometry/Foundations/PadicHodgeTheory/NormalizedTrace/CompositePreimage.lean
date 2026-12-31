import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.CompositeProjection
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.Preimage
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

def subOneInverseComposite (γ : Au l) : ℕ → ℕ → ℂ_[l] → ℂ_[l]
  | _, 0, _ => 0
  | N, j + 1, x => subOneInverseComposite γ (N + 1) j x + subOneInverseStep N (chosenPrimitiveRoot l N) γ (normalizedTraceComposite (N + 1) j x)

def subOneInverseProps (ν : ℕ) (γ : Au l) (N j : ℕ) : Prop :=
  (∀ x ∈ PadicCyclotomicLayer l (N + j), subOneInverseComposite γ N j x ∈ PadicCyclotomicLayer l (N + j)) ∧
  (∀ x ∈ PadicCyclotomicLayer l (N + j), γ (subOneInverseComposite γ N j x) - subOneInverseComposite γ N j x = x - normalizedTraceComposite N j x) ∧
  (∀ x ∈ PadicCyclotomicLayer l (N + j), normalizedTraceComposite N j (subOneInverseComposite γ N j x) = 0) ∧
  (∀ x ∈ PadicCyclotomicLayer l (N + j), ‖chosenPrimitiveRoot l N - 1‖ ^ (l + l ^ ν) * ‖subOneInverseComposite γ N j x‖ ≤ ‖x‖) ∧
  (∀ x ∈ PadicCyclotomicLayer l (N + j), ∀ y ∈ PadicCyclotomicLayer l (N + j),
    subOneInverseComposite γ N j (x + y) = subOneInverseComposite γ N j x + subOneInverseComposite γ N j y)

section
variable (hG1 : G1) (ν : ℕ) (hν : 2 ≤ ν) (γ : Au l) (hγ : Iso γ) (hc : ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹)
include hG1 hν hγ hc

theorem subOneInverseStep_zero (M : ℕ) (hνM : ν ≤ M) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
    {x : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l M) : subOneInverseStep M z γ x = 0 := by
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  have hcf := rootPowerCoeffs_eq hG1 M (by omega) z hz (x := x) (fun i => if i = 0 then x else 0)
    (fun i => by split_ifs; exacts [hx, zero_mem _])
    (by simp [ite_mul, Finset.sum_ite_eq', Finset.mem_range, hl0])
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hi0, hil⟩ := Finset.mem_erase.1 hi
  have hl := Finset.mem_range.1 hil
  have h0 := Nat.pos_of_ne_zero hi0
  have hs := subOneInverseCoeff_spec hG1 ν M hν hνM γ hγ hc z hz x i h0 hl
  rw [hcf i hl, if_neg hi0, zero_mul] at hs
  have : subOneInverseCoeff M z γ x i = 0 :=
    subOneInverseCoeff_uniq hG1 ν M hν hνM γ hγ hc z hz i h0 hl _ 0 hs.1 (zero_mem _)
      (by rw [hs.2.1]; simp)
  rw [this, zero_mul]

theorem normalizedTraceComposite_succ_eq (j : ℕ) : ∀ N, ν ≤ N → ∀ x ∈ PadicCyclotomicLayer l (N + j),
    normalizedTraceComposite N (j + 1) x = normalizedTraceComposite N j x := by
  induction j with
  | zero =>
    intro N hN x hx
    show normalizedTraceStep N (chosenPrimitiveRoot l N) x = x
    exact normalizedTraceStep_self hG1 N (by omega) _ (chosenPrimitiveRoot_spec N) (by simpa using hx)
  | succ j ih =>
    intro N hN x hx
    show normalizedTraceStep N (chosenPrimitiveRoot l N) (normalizedTraceComposite (N + 1) (j + 1) x) =
      normalizedTraceStep N (chosenPrimitiveRoot l N) (normalizedTraceComposite (N + 1) j x)
    rw [ih (N + 1) (by omega) x (by rw [show N + 1 + j = N + (j + 1) by omega]; exact hx)]

theorem subOneInverseComposite_succ_eq (j : ℕ) : ∀ N, ν ≤ N → ∀ x ∈ PadicCyclotomicLayer l (N + j),
    subOneInverseComposite γ N (j + 1) x = subOneInverseComposite γ N j x := by
  induction j with
  | zero =>
    intro N hN x hx
    show 0 + subOneInverseStep N (chosenPrimitiveRoot l N) γ x = 0
    rw [subOneInverseStep_zero hG1 ν hν γ hγ hc N hN _ (chosenPrimitiveRoot_spec N) (by simpa using hx), add_zero]
  | succ j ih =>
    intro N hN x hx
    have hx' : x ∈ PadicCyclotomicLayer l (N + 1 + j) := by rw [show N + 1 + j = N + (j + 1) by omega]; exact hx
    show subOneInverseComposite γ (N + 1) (j + 1) x + subOneInverseStep N (chosenPrimitiveRoot l N) γ (normalizedTraceComposite (N + 1) (j + 1) x) =
      subOneInverseComposite γ (N + 1) j x + subOneInverseStep N (chosenPrimitiveRoot l N) γ (normalizedTraceComposite (N + 1) j x)
    rw [ih (N + 1) (by omega) x hx', normalizedTraceComposite_succ_eq hG1 ν hν γ hγ hc j (N + 1) (by omega) x hx']

theorem subOneInverseProps_all (j : ℕ) : ∀ N, ν ≤ N → subOneInverseProps ν γ N j := by
  induction j with
  | zero =>
    intro N _
    unfold subOneInverseProps
    refine ⟨fun _ _ => zero_mem _, fun x _ => ?_, fun _ _ => rfl, fun x _ => ?_, fun _ _ _ _ => ?_⟩
    · show γ 0 - 0 = x - x; simp
    · show _ * ‖(0 : ℂ_[l])‖ ≤ _; simp
    · show (0 : ℂ_[l]) = 0 + 0; simp
  | succ j ih =>
    intro N hN
    obtain ⟨w1, w2, w3, w4, w5⟩ := ih (N + 1) (by omega)
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := normalizedTraceProps_all hG1 ν hν γ hγ hc j (N + 1) (by omega)
    have hz := chosenPrimitiveRoot_spec (l := l) N
    have hrel := chosenPrimitiveRoot_rel hG1 (l := l) N
    have hle := chosenPrimitiveRoot_le hG1 (l := l) N
    obtain ⟨h0, h1⟩ := chosenPrimitiveRoot_bd hG1 (l := l) N
    have hmono : PadicCyclotomicLayer l (N + 1) ≤ PadicCyclotomicLayer l (N + 1 + j) := cyclotomicLayer_mono (by omega)
    have hYY : ∀ x, subOneInverseComposite γ N (j + 1) x =
        subOneInverseComposite γ (N + 1) j x + subOneInverseStep N (chosenPrimitiveRoot l N) γ (normalizedTraceComposite (N + 1) j x) := fun x => rfl
    have hR : ∀ x, normalizedTraceComposite N (j + 1) x = normalizedTraceStep N (chosenPrimitiveRoot l N) (normalizedTraceComposite (N + 1) j x) :=
      fun x => rfl
    have hYm : ∀ x, subOneInverseStep N (chosenPrimitiveRoot l N) γ x ∈ PadicCyclotomicLayer l (N + 1) :=
      fun x => subOneInverseStep_mem hG1 ν N hν hN γ hγ hc _ hz x
    unfold subOneInverseProps
    rw [show N + (j + 1) = N + 1 + j by omega]
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
    · rw [hYY]; exact add_mem (w1 x hx) (hmono (hYm _))
    · rw [hYY, hR, map_add]
      have m := apply_subOneInverseStep_sub_self hG1 ν N hν hN γ hγ hc _ hz (i1 x hx)
      have := w2 x hx
      linear_combination this + m
    · rw [hR, hYY]
      have e := i3 _ _ 1 (w1 x hx) (hmono (hYm (normalizedTraceComposite (N + 1) j x))) (one_mem _)
      rw [one_mul, one_mul, w3 x hx, i2 _ (hYm (normalizedTraceComposite (N + 1) j x)), zero_add] at e
      rw [e]
      exact subOneInverseStep_P hG1 ν N hν hN γ hγ hc _ hz _
    · rw [hYY]
      set q := ‖chosenPrimitiveRoot l N - 1‖ with hq
      have hA : q ^ (l + l ^ ν) * ‖subOneInverseComposite γ (N + 1) j x‖ ≤ ‖x‖ :=
        le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le hle _) (norm_nonneg _)) (w4 x hx)
      have hl : l + l ^ ν = (l - 1 + l ^ ν) + 1 := by have := (Fact.out : l.Prime).one_lt; omega
      have hB : q ^ (l + l ^ ν) * ‖subOneInverseStep N (chosenPrimitiveRoot l N) γ (normalizedTraceComposite (N + 1) j x)‖ ≤ ‖x‖ := by
        rw [hl, pow_succ', mul_assoc]
        have hb := subOneInverseStep_bd hG1 ν N hν hN γ hγ hc _ hz (i1 x hx)
        have h5 := i5 x hx
        rw [hrel] at h5
        exact le_trans (mul_le_mul_of_nonneg_left hb h0.le) h5
      refine le_trans (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) (by positivity)) ?_
      rw [mul_max_of_nonneg _ _ (by positivity)]
      exact max_le hA hB
    · rw [hYY, hYY, hYY, w5 x hx y hy]
      have e := i3 x y 1 hx hy (one_mem _)
      rw [one_mul, one_mul] at e
      rw [e, subOneInverseStep_add hG1 ν N hν hN γ hγ hc _ hz (i1 x hx) (i1 y hy)]
      ring

end

end PadicSections.G.SectionDatumSenTheory
