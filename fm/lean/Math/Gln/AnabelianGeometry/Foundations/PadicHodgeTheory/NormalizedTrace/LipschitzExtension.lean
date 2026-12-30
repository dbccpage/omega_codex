import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

def isLimitAlong (S : Set ℂ_[l]) (f : ℂ_[l] → ℂ_[l]) (x r : ℂ_[l]) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ s ∈ S, ‖x - s‖ < δ → ‖r - f s‖ < ε

def isAdherentPointOf (S : Set ℂ_[l]) (x : ℂ_[l]) : Prop := ∀ δ > 0, ∃ s ∈ S, ‖x - s‖ < δ

def extendByLimits (S : Set ℂ_[l]) (f : ℂ_[l] → ℂ_[l]) (x : ℂ_[l]) : ℂ_[l] :=
  if h : ∃ r, isLimitAlong S f x r then Classical.choose h else 0

theorem isLimitAlong_approx {S : Set ℂ_[l]} {f : ℂ_[l] → ℂ_[l]} {x r : ℂ_[l]} (hx : isAdherentPointOf S x)
    (h : isLimitAlong S f x r) : ∀ ε > 0, ∃ s ∈ S, ‖x - s‖ < ε ∧ ‖r - f s‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := h ε hε
  obtain ⟨s, hs, hxs⟩ := hx (min δ ε) (lt_min hδ hε)
  exact ⟨s, hs, lt_of_lt_of_le hxs (min_le_right _ _), hδ' s hs (lt_of_lt_of_le hxs (min_le_left _ _))⟩

theorem isLimitAlong_uniq {S : Set ℂ_[l]} {f : ℂ_[l] → ℂ_[l]} {x r r' : ℂ_[l]} (hx : isAdherentPointOf S x)
    (h1 : isLimitAlong S f x r) (h2 : isLimitAlong S f x r') : r = r' := by
  have key : ∀ ε > 0, ‖r - r'‖ < 2 * ε := by
    intro ε hε
    obtain ⟨δ1, hδ1, h1'⟩ := h1 ε hε
    obtain ⟨δ2, hδ2, h2'⟩ := h2 ε hε
    obtain ⟨s, hs, hxs⟩ := hx (min δ1 δ2) (lt_min hδ1 hδ2)
    have a := h1' s hs (lt_of_lt_of_le hxs (min_le_left _ _))
    have b := h2' s hs (lt_of_lt_of_le hxs (min_le_right _ _))
    calc ‖r - r'‖ = ‖(r - f s) - (r' - f s)‖ := by congr 1; ring
      _ ≤ ‖r - f s‖ + ‖r' - f s‖ := norm_sub_le _ _
      _ < 2 * ε := by linarith
  have : ‖r - r'‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖r - r'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have := key (‖r - r'‖ / 2) (by positivity)
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

theorem isLimitAlong_exists {S : Set ℂ_[l]} {f : ℂ_[l] → ℂ_[l]} (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ A * ‖u - v‖) {x : ℂ_[l]} (hx : isAdherentPointOf S x) :
    ∃ r, isLimitAlong S f x r := by
  have hs : ∀ k : ℕ, ∃ s ∈ S, ‖x - s‖ < 1 / ((k : ℝ) + 1) := fun k => hx _ (by positivity)
  choose s hsS hsx using hs
  have hcs : CauchySeq (fun k => f (s k)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * (A + 1) / ε)
    refine ⟨K, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hK1 : 1 / ((K : ℝ) + 1) < ε / (2 * (A + 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      rw [div_lt_iff₀ hε] at hK; nlinarith
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have e1 := hsx n
    have e2 := hsx K
    calc ‖f (s n) - f (s K)‖ ≤ A * ‖s n - s K‖ := hf _ (hsS n) _ (hsS K)
      _ ≤ A * (‖x - s n‖ + ‖x - s K‖) := by
          apply mul_le_mul_of_nonneg_left _ hA
          calc ‖s n - s K‖ = ‖(x - s K) - (x - s n)‖ := by congr 1; ring
            _ ≤ ‖x - s K‖ + ‖x - s n‖ := norm_sub_le _ _
            _ = _ := add_comm _ _
      _ ≤ A * (2 * (ε / (2 * (A + 1)))) := by
          apply mul_le_mul_of_nonneg_left _ hA; linarith
      _ < ε := by
          rw [show A * (2 * (ε / (2 * (A + 1)))) = ε * (A / (A + 1)) by field_simp]
          have : A / (A + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
          nlinarith
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨r, fun ε hε => ?_⟩
  set δ := ε / (4 * (A + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  rw [Metric.tendsto_atTop] at hr
  obtain ⟨K1, hK1⟩ := hr (ε / 2) (by positivity)
  obtain ⟨K2, hK2⟩ := exists_nat_gt (1 / δ)
  set k := max K1 K2
  have hk1 := hK1 k (le_max_left _ _)
  rw [dist_eq_norm] at hk1
  have hk2 : 1 / ((k : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ0] at hK2
    have : (K2 : ℝ) ≤ k := by exact_mod_cast le_max_right _ _
    nlinarith
  refine ⟨δ, hδ0, fun t ht hxt => ?_⟩
  have hsk := lt_trans (hsx k) hk2
  calc ‖r - f t‖ = ‖(r - f (s k)) + (f (s k) - f t)‖ := by congr 1; ring
    _ ≤ ‖r - f (s k)‖ + ‖f (s k) - f t‖ := norm_add_le _ _
    _ ≤ ‖f (s k) - r‖ + A * (‖x - s k‖ + ‖x - t‖) := by
        rw [norm_sub_rev (r) (f (s k))]
        refine add_le_add le_rfl (le_trans (hf _ (hsS k) _ ht) (mul_le_mul_of_nonneg_left ?_ hA))
        calc ‖s k - t‖ = ‖(x - t) - (x - s k)‖ := by congr 1; ring
          _ ≤ ‖x - t‖ + ‖x - s k‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
    _ < ε / 2 + A * (2 * δ) := by
        have : A * (‖x - s k‖ + ‖x - t‖) ≤ A * (2 * δ) := by
          apply mul_le_mul_of_nonneg_left _ hA; linarith
        linarith
    _ ≤ ε := by
        rw [hδ, show A * (2 * (ε / (4 * (A + 1)))) = (ε / 2) * (A / (A + 1)) by field_simp; ring]
        have : A / (A + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        nlinarith

theorem extendByLimits_spec {S : Set ℂ_[l]} {f : ℂ_[l] → ℂ_[l]} (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ A * ‖u - v‖) {x : ℂ_[l]} (hx : isAdherentPointOf S x) :
    isLimitAlong S f x (extendByLimits S f x) := by
  have h := isLimitAlong_exists A hA hf hx
  unfold extendByLimits; rw [dif_pos h]; exact Classical.choose_spec h

theorem extendByLimits_eq {S : Set ℂ_[l]} {f : ℂ_[l] → ℂ_[l]} (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ A * ‖u - v‖) {x r : ℂ_[l]} (hx : isAdherentPointOf S x)
    (h : isLimitAlong S f x r) : extendByLimits S f x = r :=
  isLimitAlong_uniq hx (extendByLimits_spec A hA hf hx) h

theorem isLimitAlong_pt {S : Set ℂ_[l]} {f : ℂ_[l] → ℂ_[l]} (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ A * ‖u - v‖) {x : ℂ_[l]} (hxS : x ∈ S) :
    isLimitAlong S f x (f x) := by
  intro ε hε
  refine ⟨ε / (A + 1), by positivity, fun s hs hxs => ?_⟩
  calc ‖f x - f s‖ ≤ A * ‖x - s‖ := hf _ hxS _ hs
    _ ≤ A * (ε / (A + 1)) := mul_le_mul_of_nonneg_left hxs.le hA
    _ < ε := by
        rw [show A * (ε / (A + 1)) = ε * (A / (A + 1)) by ring]
        have : A / (A + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith

end PadicSections.G.SectionDatumSenTheory
