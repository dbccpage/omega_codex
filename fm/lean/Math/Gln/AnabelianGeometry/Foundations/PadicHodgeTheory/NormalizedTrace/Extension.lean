import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.ConstantBound
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

def normalizedTraceExtended (N : ℕ) : ℂ_[l] → ℂ_[l] := extendByLimits (cyclotomicTowerUnion₂ l N) (normalizedTraceOnUnion N)

theorem T3_zero_of (w : ℂ_[l]) (K : ℝ) (h : ∀ η > 0, ‖w‖ < K * η) : w = 0 := by
  by_contra hne
  have hp : 0 < ‖w‖ := norm_pos_iff.2 hne
  have hK : 0 < K := by
    by_contra hK; push Not at hK
    have := h 1 one_pos; nlinarith [norm_nonneg w]
  have := h (‖w‖ / K) (by positivity)
  rw [mul_div_cancel₀ _ hK.ne'] at this
  exact lt_irrefl _ this

theorem T3_prj (hG0 : G0) (hG1 : G1) (hAx : AxLemma₄) (ν N : ℕ) (hν : 2 ≤ ν) (hνN : ν ≤ N) (γ : Au l)
    (hγ : Iso γ) (hc : ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹) :
    Prj γ N ((l : ℝ) ^ (((l : ℝ) ^ ν + 2) / (l : ℝ) ^ N)) (normalizedTraceExtended N) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := cyclotomicTowerUnion₂_props hG1 ν hν γ hγ hc N hνN
  set S := cyclotomicTowerUnion₂ l N with hS
  set L := (l : ℝ) ^ (((l : ℝ) ^ ν + 2) / (l : ℝ) ^ N) with hL
  set q := ‖chosenPrimitiveRoot l N - 1‖ with hq
  obtain ⟨hq0, hq1⟩ := chosenPrimitiveRoot_bd hG1 (l := l) N
  set A := (q ^ l)⁻¹ with hA
  set B := (q ^ (l + l ^ ν))⁻¹ with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨hAL, hBL⟩ := T3_Lbd hG1 (l := l) ν N hν
  have two : ∀ {u v : ℂ_[l]}, u ∈ S → v ∈ S → ∃ j, u ∈ PadicCyclotomicLayer l (N + j) ∧ v ∈ PadicCyclotomicLayer l (N + j) := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨max a b, cyclotomicLayer_mono (by omega) ha, cyclotomicLayer_mono (by omega) hb⟩
  have hSsub : ∀ {u v}, u ∈ S → v ∈ S → u - v ∈ S := fun hu hv => by
    obtain ⟨j, a, b⟩ := two hu hv; exact ⟨j, sub_mem a b⟩
  have hSadd : ∀ {u v}, u ∈ S → v ∈ S → u + v ∈ S := fun hu hv => by
    obtain ⟨j, a, b⟩ := two hu hv; exact ⟨j, add_mem a b⟩
  have hSmul : ∀ {c u}, c ∈ PadicCyclotomicLayer l N → u ∈ S → c * u ∈ S := fun hc' hu => by
    obtain ⟨j, a⟩ := hu; exact ⟨j, mul_mem (cyclotomicLayer_mono (by omega) hc') a⟩
  have hSγ : ∀ {u}, u ∈ S → γ u ∈ S := by
    intro u hu; obtain ⟨j, a⟩ := hu; exact ⟨j, T3a_stab γ hγ _ u a⟩
  have hS1 : (1 : ℂ_[l]) ∈ S := ⟨0, one_mem _⟩
  have hRsub : ∀ u ∈ S, ∀ v ∈ S, normalizedTraceOnUnion N u - normalizedTraceOnUnion N v = normalizedTraceOnUnion N (u - v) := by
    intro u hu v hv
    have := p2 (u - v) (hSsub hu hv) v hv 1 (one_mem _)
    rw [one_mul, one_mul, sub_add_cancel] at this
    rw [this]; ring
  have hRb : ∀ u ∈ S, ‖normalizedTraceOnUnion N u‖ ≤ A * ‖u‖ := by
    intro u hu
    have := p4 u hu
    rw [hA, inv_mul_eq_div, le_div_iff₀ (pow_pos hq0 _), mul_comm]; exact this
  have hRL : ∀ u ∈ S, ∀ v ∈ S, ‖normalizedTraceOnUnion N u - normalizedTraceOnUnion N v‖ ≤ A * ‖u - v‖ := by
    intro u hu v hv; rw [hRsub u hu v hv]; exact hRb _ (hSsub hu hv)
  have hYL : ∀ u ∈ S, ∀ v ∈ S, ‖subOneInverseOnUnion γ N u - subOneInverseOnUnion γ N v‖ ≤ B * ‖u - v‖ := by
    intro u hu v hv
    have e := p10 (u - v) (hSsub hu hv) v hv
    rw [sub_add_cancel] at e
    rw [e, add_sub_cancel_right]
    have := p9 _ (hSsub hu hv)
    rw [hB, inv_mul_eq_div, le_div_iff₀ (pow_pos hq0 _), mul_comm]; exact this
  have hD : ∀ x, IsFixedByCyclotomicKernel₂ x → isAdherentPointOf S x := fun x hx => T3_dense hG0 hAx N hx
  have hHfS : ∀ u ∈ S, IsFixedByCyclotomicKernel₂ u := by
    rintro u ⟨j, hj⟩ σ hσ h1; exact T3_fixS hG0 σ hσ h1 hj
  have hspec : ∀ x, isAdherentPointOf S x → isLimitAlong S (normalizedTraceOnUnion N) x (normalizedTraceExtended N x) :=
    fun x hx => extendByLimits_spec A hA0 hRL hx
  have happ : ∀ x, isAdherentPointOf S x → ∀ η > 0, ∃ s ∈ S, ‖x - s‖ < η ∧ ‖normalizedTraceExtended N x - normalizedTraceOnUnion N s‖ < η :=
    fun x hx => isLimitAlong_approx hx (hspec x hx)
  have hchar : ∀ x r, (∀ η > 0, ∃ s ∈ S, ‖x - s‖ < η ∧ ‖r - normalizedTraceOnUnion N s‖ < η) → normalizedTraceExtended N x = r := by
    intro x r h
    obtain ⟨hDn, hLm⟩ := isLimitAlong_of A hA0 hRL h
    exact extendByLimits_eq A hA0 hRL hDn hLm
  have hRi1 : normalizedTraceOnUnion N 1 = 1 :=
    (normalizedTraceOnUnion_eq hG1 ν hν γ hγ hc N hνN (j := 0) (x := 1) (one_mem _)).1
  refine ⟨hchar 1 1 (fun η hη => ⟨1, hS1, by simpa using hη, by simpa [hRi1] using hη⟩), fun x hx => ?_⟩
  have hDx := hD x hx
  have ap := happ x hDx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show normalizedTraceExtended N x ∈ (PadicCyclotomicLayer l N : Set ℂ_[l])
    rw [← (T3_closed hG0 N).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s, hs, -, h2⟩ := ap ε hε
    exact ⟨normalizedTraceOnUnion N s, p1 s hs, by rw [dist_eq_norm]; exact h2⟩
  · intro y hy a ha
    apply hchar
    intro η hη
    set η1 := η / (‖a‖ + 2) with hη1
    have hη10 : 0 < η1 := by positivity
    have key : ∀ u v : ℂ_[l], ‖u‖ < η1 → ‖v‖ < η1 → ‖a * u + v‖ < η := by
      intro u v hu hv
      calc ‖a * u + v‖ ≤ ‖a‖ * ‖u‖ + ‖v‖ := by rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖a‖ * η1 + η1 := by
            have := mul_le_mul_of_nonneg_left hu.le (norm_nonneg a); linarith
        _ < η := by
            rw [hη1, show ‖a‖ * (η / (‖a‖ + 2)) + η / (‖a‖ + 2) = η * ((‖a‖ + 1) / (‖a‖ + 2)) by ring]
            have : (‖a‖ + 1) / (‖a‖ + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
            nlinarith
    obtain ⟨s, hs, hs1, hs2⟩ := ap η1 hη10
    obtain ⟨s', hs', hs1', hs2'⟩ := happ y (hD y hy) η1 hη10
    refine ⟨a * s + s', hSadd (hSmul ha hs) hs', ?_, ?_⟩
    · rw [show a * x + y - (a * s + s') = a * (x - s) + (y - s') by ring]; exact key _ _ hs1 hs1'
    · rw [p2 s hs s' hs' a ha, show a * normalizedTraceExtended N x + normalizedTraceExtended N y - (a * normalizedTraceOnUnion N s + normalizedTraceOnUnion N s') =
        a * (normalizedTraceExtended N x - normalizedTraceOnUnion N s) + (normalizedTraceExtended N y - normalizedTraceOnUnion N s') by ring]
      exact key _ _ hs2 hs2'
  · apply hchar
    intro η hη
    obtain ⟨s, hs, h1, h2⟩ := ap η hη
    refine ⟨γ s, hSγ hs, by rw [← map_sub, hγ]; exact h1, ?_⟩
    rw [p3 s hs, ← map_sub, hγ]; exact h2
  · have hle : ‖normalizedTraceExtended N x‖ ≤ A * ‖x‖ := by
      apply le_of_forall_pos_lt_add
      intro ε hε
      set η := ε / (A + 2) with hη
      have hη0 : 0 < η := by positivity
      obtain ⟨s, hs, h1, h2⟩ := ap η hη0
      have hsn : ‖s‖ ≤ ‖x‖ + ‖x - s‖ := by
        calc ‖s‖ = ‖x - (x - s)‖ := by congr 1; ring
          _ ≤ ‖x‖ + ‖x - s‖ := norm_sub_le _ _
      calc ‖normalizedTraceExtended N x‖ = ‖(normalizedTraceExtended N x - normalizedTraceOnUnion N s) + normalizedTraceOnUnion N s‖ := by congr 1; ring
        _ ≤ ‖normalizedTraceExtended N x - normalizedTraceOnUnion N s‖ + ‖normalizedTraceOnUnion N s‖ := norm_add_le _ _
        _ ≤ η + A * (‖x‖ + η) := by
            have := le_trans (hRb s hs) (mul_le_mul_of_nonneg_left (le_trans hsn (by linarith : ‖x‖ + ‖x - s‖ ≤ ‖x‖ + η)) hA0)
            linarith
        _ < A * ‖x‖ + ε := by
            rw [hη, show ε / (A + 2) + A * (‖x‖ + ε / (A + 2)) = A * ‖x‖ + ε * ((A + 1) / (A + 2)) by ring]
            have : (A + 1) / (A + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
            nlinarith
    exact le_trans hle (mul_le_mul_of_nonneg_right hAL (norm_nonneg _))
  · have hle : ‖x - normalizedTraceExtended N x‖ ≤ B * ‖γ x - x‖ := by
      apply le_of_forall_pos_lt_add
      intro ε hε
      set η := ε / (2 * B + 3) with hη
      have hη0 : 0 < η := by positivity
      obtain ⟨s, hs, h1, h2⟩ := ap η hη0
      have hg : ‖γ s - s‖ ≤ ‖γ x - x‖ + 2 * ‖x - s‖ := by
        calc ‖γ s - s‖ = ‖(γ x - x) - γ (x - s) + (x - s)‖ := by rw [map_sub]; congr 1; ring
          _ ≤ ‖(γ x - x) - γ (x - s)‖ + ‖x - s‖ := norm_add_le _ _
          _ ≤ ‖γ x - x‖ + ‖γ (x - s)‖ + ‖x - s‖ := by linarith [norm_sub_le (γ x - x) (γ (x - s))]
          _ = _ := by rw [hγ]; ring
      have h5 : ‖s - normalizedTraceOnUnion N s‖ ≤ B * ‖γ s - s‖ := by
        have := p5 s hs
        rw [hB, inv_mul_eq_div, le_div_iff₀ (pow_pos hq0 _), mul_comm]; exact this
      calc ‖x - normalizedTraceExtended N x‖ = ‖(x - s) + (s - normalizedTraceOnUnion N s) - (normalizedTraceExtended N x - normalizedTraceOnUnion N s)‖ := by
            congr 1; ring
        _ ≤ ‖x - s‖ + ‖s - normalizedTraceOnUnion N s‖ + ‖normalizedTraceExtended N x - normalizedTraceOnUnion N s‖ := by
            linarith [norm_sub_le ((x - s) + (s - normalizedTraceOnUnion N s)) (normalizedTraceExtended N x - normalizedTraceOnUnion N s),
              norm_add_le (x - s) (s - normalizedTraceOnUnion N s)]
        _ ≤ η + B * (‖γ x - x‖ + 2 * η) + η := by
            have := le_trans h5 (mul_le_mul_of_nonneg_left (le_trans hg (by linarith : ‖γ x - x‖ + 2 * ‖x - s‖ ≤ ‖γ x - x‖ + 2 * η)) hB0)
            linarith
        _ < B * ‖γ x - x‖ + ε := by
            rw [hη, show ε / (2 * B + 3) + B * (‖γ x - x‖ + 2 * (ε / (2 * B + 3))) + ε / (2 * B + 3) =
              B * ‖γ x - x‖ + ε * ((2 * B + 2) / (2 * B + 3)) by ring]
            have : (2 * B + 2) / (2 * B + 3) < 1 := by rw [div_lt_one (by linarith)]; linarith
            nlinarith
    exact le_trans hle (mul_le_mul_of_nonneg_right hBL (norm_nonneg _))
  · set z := extendByLimits S (subOneInverseOnUnion γ N) x with hz
    have hYspec := extendByLimits_spec B hB0 hYL hDx
    have apY := isLimitAlong_approx hDx hYspec
    refine ⟨z, ?_, ?_, ?_⟩
    · intro σ hσ h1
      apply sub_eq_zero.1
      apply T3_zero_of _ 2
      intro η hη
      obtain ⟨s, hs, -, h2⟩ := apY η hη
      have hfix : σ (subOneInverseOnUnion γ N s) = subOneInverseOnUnion γ N s := hHfS _ (p6 s hs) σ hσ h1
      calc ‖σ z - z‖ = ‖σ (z - subOneInverseOnUnion γ N s) - (z - subOneInverseOnUnion γ N s)‖ := by
            rw [map_sub, hfix]; congr 1; ring
        _ ≤ ‖σ (z - subOneInverseOnUnion γ N s)‖ + ‖z - subOneInverseOnUnion γ N s‖ := norm_sub_le _ _
        _ < 2 * η := by rw [hσ]; linarith
    · apply hchar
      intro η hη
      obtain ⟨s, hs, -, h2⟩ := apY η hη
      exact ⟨subOneInverseOnUnion γ N s, p6 s hs, h2, by rw [p8 s hs, sub_zero, norm_zero]; exact hη⟩
    · apply sub_eq_zero.1
      apply T3_zero_of _ 5
      intro η hη
      obtain ⟨δ1, hδ1, hδ1'⟩ := hspec x hDx η hη
      obtain ⟨δ2, hδ2, hδ2'⟩ := hYspec η hη
      obtain ⟨s, hs, hxs⟩ := hDx (min η (min δ1 δ2)) (lt_min hη (lt_min hδ1 hδ2))
      have a1 : ‖x - s‖ < η := lt_of_lt_of_le hxs (min_le_left _ _)
      have a2 := hδ1' s hs (lt_of_lt_of_le hxs (le_trans (min_le_right _ _) (min_le_left _ _)))
      have a3 := hδ2' s hs (lt_of_lt_of_le hxs (le_trans (min_le_right _ _) (min_le_right _ _)))
      have e7 := p7 s hs
      have ew : x - normalizedTraceExtended N x - (γ z - z) = (x - s) - (normalizedTraceExtended N x - normalizedTraceOnUnion N s) -
          γ (z - subOneInverseOnUnion γ N s) + (z - subOneInverseOnUnion γ N s) := by
        rw [map_sub]; linear_combination (-1 : ℂ_[l]) * e7
      rw [ew]
      have n3 : ‖γ (z - subOneInverseOnUnion γ N s)‖ < η := by rw [hγ]; exact a3
      calc _ ≤ ‖(x - s) - (normalizedTraceExtended N x - normalizedTraceOnUnion N s) - γ (z - subOneInverseOnUnion γ N s)‖ +
            ‖z - subOneInverseOnUnion γ N s‖ := norm_add_le _ _
        _ ≤ ‖x - s‖ + ‖normalizedTraceExtended N x - normalizedTraceOnUnion N s‖ + ‖γ (z - subOneInverseOnUnion γ N s)‖ +
            ‖z - subOneInverseOnUnion γ N s‖ := by
            linarith [norm_sub_le ((x - s) - (normalizedTraceExtended N x - normalizedTraceOnUnion N s)) (γ (z - subOneInverseOnUnion γ N s)),
              norm_sub_le (x - s) (normalizedTraceExtended N x - normalizedTraceOnUnion N s)]
        _ < 5 * η := by linarith

end PadicSections.G.SectionDatumSenTheory
