import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums
noncomputable section
open Classical
namespace PadicSections.G.TiltAlgebraicClosedness
open PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C] {B : Type} [Field B] [CharP B l]
  {O : ValuationSubring B} {sh : B →*₀ C} {θ : WittVector l O →+* C}

theorem charP_tiltRing : CharP O l := inferInstanceAs (CharP O.toSubring l)

theorem O_perfect (hT : IsTiltOf O sh θ) : PerfectRing O l := by
  haveI := charP_tiltRing (l := l) (O := O)
  refine PerfectRing.ofSurjective O l fun a => ?_
  obtain ⟨c, hc⟩ := hT.perf.2 (a : B)
  have hc1 : ‖sh c‖ ≤ 1 := by
    have h1 := (hT.mem a).1 a.2
    rw [← hc, map_pow, norm_pow] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : l.Prime).ne_zero).1 h1
  refine ⟨⟨c, (hT.mem c).2 hc1⟩, Subtype.ext ?_⟩
  simp only [frobenius_def]
  push_cast
  exact hc

theorem add_int (hT : IsTiltOf O sh θ) (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) (a b : O) :
    ‖sh ((a : B) + b) - sh a - sh b‖ ≤ (l : ℝ)⁻¹ := by
  haveI := charP_tiltRing (l := l) (O := O)
  haveI := O_perfect hT
  set w := WittVector.teichmuller l (a + b) - WittVector.teichmuller l a - WittVector.teichmuller l b
  have hw : w.coeff 0 = 0 := by
    rw [← WittVector.constantCoeff_apply]
    simp only [w, map_sub, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    ring
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 ((WittVector.mem_span_p_iff_coeff_zero_eq_zero w).2 hw)
  have h2 : θ w = sh ((a : B) + b) - sh a - sh b := by
    simp only [w, map_sub, hT.th.1]
    push_cast; rfl
  rw [← h2, ← hu, map_mul, map_natCast, norm_mul, hl]
  have := hT.th.2 u
  calc ‖θ u‖ * (l : ℝ)⁻¹ ≤ 1 * (l : ℝ)⁻¹ := by gcongr
    _ = _ := one_mul _

theorem add_gen (hT : IsTiltOf O sh θ) (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) (a b : B) :
    ‖sh (a + b) - sh a - sh b‖ ≤ (l : ℝ)⁻¹ * max ‖sh a‖ ‖sh b‖ := by
  wlog hab : ‖sh b‖ ≤ ‖sh a‖ generalizing a b
  · have := this b a (le_of_not_ge hab)
    rw [add_comm b a, max_comm] at this
    calc ‖sh (a + b) - sh a - sh b‖ = ‖sh (a + b) - sh b - sh a‖ := by congr 1; ring
      _ ≤ _ := this
  by_cases ha : a = 0
  · subst ha
    simp only [zero_add, map_zero, sub_zero, sub_self, norm_zero]
    positivity
  have hu : ‖sh (b / a)‖ ≤ 1 := by
    rw [map_div₀, norm_div, div_le_one (norm_pos_iff.2 ((map_ne_zero sh).2 ha))]; exact hab
  have h1 := add_int hT hl ⟨1, (hT.mem 1).2 (by simp)⟩ ⟨b / a, (hT.mem _).2 hu⟩
  simp only at h1
  have e1 : a + b = a * (1 + b / a) := by field_simp
  have e2 : b = a * (b / a) := by field_simp
  rw [max_eq_left hab]
  calc ‖sh (a + b) - sh a - sh b‖ = ‖sh a‖ * ‖sh (1 + b / a) - sh 1 - sh (b / a)‖ := by
        rw [← norm_mul]; congr 1
        have e3 : sh b = sh a * sh (b / a) := by rw [← map_mul, ← e2]
        rw [e1, map_mul, e3, map_one]; ring
    _ ≤ ‖sh a‖ * (l : ℝ)⁻¹ := by gcongr
    _ = _ := mul_comm _ _

variable [IsUltrametricDist C]

theorem norm_neg' (a : B) : ‖sh (-a)‖ = ‖sh a‖ := by
  have h : sh (-a) ^ 2 = sh a ^ 2 := by rw [← map_pow, ← map_pow, neg_sq]
  have h2 := congrArg norm h
  rw [norm_pow, norm_pow] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem ult (hT : IsTiltOf O sh θ) (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) (a b : B) :
    ‖sh (a + b)‖ ≤ max ‖sh a‖ ‖sh b‖ := by
  have h1 := add_gen hT hl a b
  have hl1 : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  calc ‖sh (a + b)‖ = ‖(sh a + sh b) + (sh (a + b) - sh a - sh b)‖ := by congr 1; ring
    _ ≤ max ‖sh a + sh b‖ ‖sh (a + b) - sh a - sh b‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ _ := max_le (IsUltrametricDist.norm_add_le_max _ _)
        (h1.trans (mul_le_of_le_one_left (le_max_of_le_left (norm_nonneg _)) hl1))

theorem norm_sharp_sub_le_max₂ (hT : IsTiltOf O sh θ) (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) (a b : B) :
    ‖sh (a - b)‖ ≤ max ‖sh a‖ ‖sh b‖ := by
  rw [sub_eq_add_neg, ← norm_neg' (sh := sh) b]; exact ult hT hl a (-b)

theorem sum_near (hT : IsTiltOf O sh θ) (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) {ι : Type} (s : Finset ι) (u : ι → B)
    (M : ℝ) (hM : 0 ≤ M) (hu : ∀ i ∈ s, ‖sh (u i)‖ ≤ M) :
    ‖sh (∑ i ∈ s, u i)‖ ≤ M ∧ ‖sh (∑ i ∈ s, u i) - ∑ i ∈ s, sh (u i)‖ ≤ (l : ℝ)⁻¹ * M := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, map_zero, sub_self, norm_zero]
    exact ⟨hM, by positivity⟩
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have h3 := hu i (Finset.mem_insert_self i s)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨(ult hT hl _ _).trans (max_le h3 h1), ?_⟩
    have h4 := add_gen hT hl (u i) (∑ j ∈ s, u j)
    calc ‖sh (u i + ∑ j ∈ s, u j) - (sh (u i) + ∑ j ∈ s, sh (u j))‖
        = ‖(sh (u i + ∑ j ∈ s, u j) - sh (u i) - sh (∑ j ∈ s, u j)) +
            (sh (∑ j ∈ s, u j) - ∑ j ∈ s, sh (u j))‖ := by congr 1; ring
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := max_le (h4.trans (by gcongr; exact max_le h3 h1)) h2

end PadicSections.G.TiltAlgebraicClosedness
