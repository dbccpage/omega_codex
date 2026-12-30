import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.GeneratingSubring
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
namespace TeichmullerExpansionApprox
open PadicSections.G.SectionDatumSenTheory LtL_P2_A LtL_P4_T

theorem approxT {l q : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (ϖ : k.1) (hU : HilbertFormsHodgeTate.IsUniformizerWithResiduePower k ϖ q) :
    ∃ g > 0, ∀ c ∈ k.1, ‖c‖ ≤ 1 → ∃ t ∈ k.1, t ^ (l ^ g) = t ∧ ‖c - t‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  obtain ⟨-, -, ϖ', q', hUf', -, ζ, hζk, hζq, hζu⟩ := PadicSections.G.LocalFieldUniformizerData.U0_of l k
  obtain ⟨g, hg, hq'⟩ := hUf'.2.2.1
  refine ⟨g, hg, fun c hc hc1 => ?_⟩
  have hsm : ∀ a ∈ k.1, ‖a‖ < 1 → ‖a‖ ≤ ‖(ϖ : ℂ_[l])‖ := fun a ha => (hU.2.2.2 a ha).1
  rcases lt_or_eq_of_le hc1 with hlt | heq
  · refine ⟨0, zero_mem _, ?_, ?_⟩
    · exact zero_pow (pow_pos (Fact.out : l.Prime).pos g).ne'
    · rw [sub_zero]; exact hsm c hc hlt
  · obtain ⟨i, hi⟩ := hζu c hc heq
    refine ⟨ζ ^ i, pow_mem hζk i, ?_, hsm _ (sub_mem hc (pow_mem hζk i)) hi⟩
    rw [← pow_mul, mul_comm, pow_mul, ← hq', hζq]

theorem norm_sub_teichmuller_eq_one {l : ℕ} [Fact l.Prime] (g : ℕ) (hg : 0 < g) (t s : ℂ_[l]) (ht : t ^ (l ^ g) = t) (hs : s ^ (l ^ g) = s)
    (hne : t ≠ s) : ‖t - s‖ = 1 := by
  have h2 : 2 ≤ l ^ g := le_trans (Fact.out : l.Prime).two_le (Nat.le_self_pow hg.ne' l)
  have ht1 := unit_of_pow t _ h2 ht
  have hs1 := unit_of_pow s _ h2 hs
  have hle : ‖t - s‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht1 (by rw [norm_neg]; exact hs1))
  by_contra hc
  have hlt : ‖t - s‖ < 1 := lt_of_le_of_ne hle hc
  exact hne (teich_uniq s t g hg hs1 ht1 hs ht hlt).symm

theorem step1 {l q : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (ϖ : k.1) (hU : HilbertFormsHodgeTate.IsUniformizerWithResiduePower k ϖ q) (g : ℕ)
    (hT : ∀ c ∈ k.1, ‖c‖ ≤ 1 → ∃ t ∈ k.1, t ^ (l ^ g) = t ∧ ‖c - t‖ ≤ ‖(ϖ : ℂ_[l])‖)
    (e : ℕ) (he : ‖(ϖ : ℂ_[l])‖ ^ e = (l : ℝ)⁻¹) (c : ℂ_[l]) (hc : c ∈ k.1) (hc1 : ‖c‖ ≤ 1) :
    ∃ t : ℕ → ℂ_[l], (∀ m, t m ∈ k.1 ∧ t m ^ (l ^ g) = t m) ∧ ∃ c' ∈ k.1, ‖c'‖ ≤ 1 ∧
      c = ∑ m ∈ Finset.range e, t m * (ϖ : ℂ_[l]) ^ m + (l : ℂ_[l]) * c' := by
  have hg0 : (0 : ℂ_[l]) ^ (l ^ g) = 0 := zero_pow (pow_pos (Fact.out : l.Prime).pos g).ne'
  have hϖ0 : (ϖ : ℂ_[l]) ≠ 0 := by exact_mod_cast hU.1
  have hϖn : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.mpr hϖ0
  have hP : ∀ j : ℕ, ∃ t : ℕ → ℂ_[l], (∀ m, t m ∈ k.1 ∧ t m ^ (l ^ g) = t m) ∧ ∃ cj ∈ k.1, ‖cj‖ ≤ 1 ∧
      c = ∑ m ∈ Finset.range j, t m * (ϖ : ℂ_[l]) ^ m + (ϖ : ℂ_[l]) ^ j * cj := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => 0, fun _ => ⟨zero_mem _, hg0⟩, c, hc, hc1, by simp⟩
    | succ j ih =>
      obtain ⟨t, ht, cj, hcj, hcj1, hceq⟩ := ih
      obtain ⟨s, hs, hsq, hsd⟩ := hT cj hcj hcj1
      refine ⟨fun m => if m = j then s else t m, fun m => ?_, (cj - s) / ϖ, div_mem (sub_mem hcj hs) ϖ.2, ?_, ?_⟩
      · by_cases h : m = j
        · simp only [h, if_true]; exact ⟨hs, hsq⟩
        · simp only [h, if_false]; exact ht m
      · rw [norm_div, div_le_one hϖn]; exact hsd
      · rw [Finset.sum_range_succ]
        dsimp only
        rw [if_pos rfl]
        have e1 : ∑ m ∈ Finset.range j, (if m = j then s else t m) * (ϖ : ℂ_[l]) ^ m =
            ∑ m ∈ Finset.range j, t m * (ϖ : ℂ_[l]) ^ m :=
          Finset.sum_congr rfl fun m hm => by rw [if_neg (Finset.mem_range.mp hm).ne]
        rw [e1, hceq, pow_succ]
        field_simp
        ring
  obtain ⟨t, ht, ce, hce, hce1, hceq⟩ := hP e
  have hl0 : (l : ℂ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  refine ⟨t, ht, (ϖ : ℂ_[l]) ^ e / l * ce, mul_mem (div_mem (pow_mem ϖ.2 e) (natCast_mem _ l)) hce, ?_, ?_⟩
  · have hlp : (0 : ℝ) < (l : ℝ)⁻¹ := by have := (Fact.out : l.Prime).pos; positivity
    rw [norm_mul, norm_div, norm_pow, he, nl, div_self hlp.ne', one_mul]; exact hce1
  · rw [hceq]; field_simp

theorem expand {l q : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (ϖ : k.1) (hU : HilbertFormsHodgeTate.IsUniformizerWithResiduePower k ϖ q) (g : ℕ)
    (hT : ∀ c ∈ k.1, ‖c‖ ≤ 1 → ∃ t ∈ k.1, t ^ (l ^ g) = t ∧ ‖c - t‖ ≤ ‖(ϖ : ℂ_[l])‖)
    (e : ℕ) (he : ‖(ϖ : ℂ_[l])‖ ^ e = (l : ℝ)⁻¹) (c : ℂ_[l]) (hc : c ∈ k.1) (hc1 : ‖c‖ ≤ 1) :
    ∃ d : ℕ → ℕ → ℂ_[l], (∀ n m, d n m ∈ k.1 ∧ d n m ^ (l ^ g) = d n m) ∧ ∀ N : ℕ, ∃ r ∈ k.1, ‖r‖ ≤ 1 ∧
      c = ∑ n ∈ Finset.range N, (l : ℂ_[l]) ^ n * ∑ m ∈ Finset.range e, d n m * (ϖ : ℂ_[l]) ^ m + (l : ℂ_[l]) ^ N * r := by
  have hs : ∀ x : {x : ℂ_[l] // x ∈ k.1 ∧ ‖x‖ ≤ 1}, ∃ t : ℕ → ℂ_[l], (∀ m, t m ∈ k.1 ∧ t m ^ (l ^ g) = t m) ∧
      ∃ c' : {x : ℂ_[l] // x ∈ k.1 ∧ ‖x‖ ≤ 1},
        x.1 = ∑ m ∈ Finset.range e, t m * (ϖ : ℂ_[l]) ^ m + (l : ℂ_[l]) * c'.1 := by
    intro x
    obtain ⟨t, ht, c', hc', hc'1, heq⟩ := step1 k ϖ hU g hT e he x.1 x.2.1 x.2.2
    exact ⟨t, ht, ⟨c', hc', hc'1⟩, heq⟩
  choose tF htF cF hcF using hs
  let cs : ℕ → {x : ℂ_[l] // x ∈ k.1 ∧ ‖x‖ ≤ 1} := fun N => Nat.rec ⟨c, hc, hc1⟩ (fun _ x => cF x) N
  refine ⟨fun n => tF (cs n), fun n m => htF (cs n) m, fun N => ⟨(cs N).1, (cs N).2.1, (cs N).2.2, ?_⟩⟩
  induction N with
  | zero => simp [cs]
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, hcF (cs N)]
    have : cs (N + 1) = cF (cs N) := rfl
    rw [this, pow_succ]
    ring
end TeichmullerExpansionApprox
end PadicSections.G.LocalCurveModels
