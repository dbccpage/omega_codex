import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.InductionEndpoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

def splittingBelowRank (m : ℕ) : Prop :=
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    baseFieldGroupSetting p C' G → isPolydiscActionSetting p actC act d → invariantsBoundAllOpenSubgroups act →
      ∀ (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d) (la0 : ℝ), B.m < m →
        isAdmissibleBundleFactor B → connectionSplittingBound B la0 → hasPieceDecomposition B

def splittingDescentStep : Prop :=
  charPolyBoundTheorem → ∀ m : ℕ, splittingBelowRank m →
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    baseFieldGroupSetting p C' G → isPolydiscActionSetting p actC act d → invariantsBoundAllOpenSubgroups act →
      ∀ (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d) (la0 : ℝ), B.m = m →
        isAdmissibleBundleFactor B → connectionSplittingBound B la0 →
        ∃ q : ℝ, q < 1 ∧ ∀ (x : C') (L : ℝ), (p : ℝ) < L →
          (∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (B.e r) r, w ∈ sectionsOfGrowthLe B x L r) →
          hasPieceDecomposition B ∨ ∃ x' : C', ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (B.e r) r,
            w ∈ sectionsOfGrowthLe B x' (q * L) r

section descent

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem hasPieceDecomposition_of_descent (B : polydiscConnectionBundle p C' g act d) (hp : 0 < p) {q : ℝ} (hq1 : q < 1) {la0 : ℝ}
    (hstart : ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (B.e r) r, w ∈ sectionsOfGrowthLe B 0 la0 r)
    (hstep : ∀ (x : C') (L : ℝ), (p : ℝ) < L →
      (∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (B.e r) r, w ∈ sectionsOfGrowthLe B x L r) →
      hasPieceDecomposition B ∨ ∃ x' : C', ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (B.e r) r,
        w ∈ sectionsOfGrowthLe B x' (q * L) r) :
    hasPieceDecomposition B := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set L0 := max la0 (p : ℝ) with hL0
  have hL0pos : 0 < L0 := lt_of_lt_of_le hp' (le_max_right _ _)
  have claim : ∀ k : ℕ, hasPieceDecomposition B ∨ ∃ x : C', ∀ r ∈ admissibleNormRadii C' p,
      ∀ w ∈ idempotentBundleSections (B.e r) r, w ∈ sectionsOfGrowthLe B x (max (p : ℝ) (q ^ k * L0)) r := by
    intro k
    induction k with
    | zero =>
      refine Or.inr ⟨0, fun r hr w hw => sectionsOfGrowthLe_mono B 0 ?_ r (hstart r hr w hw)⟩
      rw [pow_zero, one_mul]
      exact (le_max_left _ _).trans (le_max_right _ _)
    | succ k ih =>
      rcases ih with hP | ⟨x, hx⟩
      · exact Or.inl hP
      by_cases hle : q ^ k * L0 ≤ p
      · refine Or.inr ⟨x, fun r hr w hw => sectionsOfGrowthLe_mono B x ?_ r (hx r hr w hw)⟩
        rw [max_eq_left hle]
        exact le_max_left _ _
      · push Not at hle
        have hx' : ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (B.e r) r,
            w ∈ sectionsOfGrowthLe B x (q ^ k * L0) r := by
          intro r hr w hw
          have := hx r hr w hw
          rwa [max_eq_right hle.le] at this
        rcases hstep x _ hle hx' with hP | ⟨x', hx''⟩
        · exact Or.inl hP
        · refine Or.inr ⟨x', fun r hr w hw => sectionsOfGrowthLe_mono B x' ?_ r (hx'' r hr w hw)⟩
          rw [pow_succ]
          calc q * (q ^ k * L0) = q ^ k * q * L0 := by ring
            _ ≤ max (p : ℝ) (q ^ k * q * L0) := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hp' hL0pos) hq1
  have hn' : q ^ n * L0 ≤ p := by
    rw [lt_div_iff₀ hL0pos] at hn
    exact hn.le
  rcases claim n with hP | ⟨x, hx⟩
  · exact hP
  · refine hasPieceDecomposition_of_growth B x fun r hr w hw => ?_
    have := hx r hr w hw
    rwa [max_eq_left hn'] at this

end descent

theorem splittingInduction_of (h : splittingDescentStep) : splittingInduction := by
  intro hCP
  suffices H : ∀ m, splittingBelowRank m by
    intro p C' _ _ g G _ _ actC act d hb hS hI B la0 hSB hbd
    exact H (B.m + 1) p C' g G actC act d hb hS hI B la0 (Nat.lt_succ_self _) hSB hbd
  intro m
  induction m with
  | zero =>
    intro p C' _ _ g G _ _ actC act d hb hS hI B la0 hm
    exact absurd hm (Nat.not_lt_zero _)
  | succ m ih =>
    intro p C' _ _ g G _ _ actC act d hb hS hI B la0 hm hSB hbd
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | heq
    · exact ih p C' g G actC act d hb hS hI B la0 hlt hSB hbd
    · obtain ⟨q, hq1, hstep⟩ := h hCP m ih p C' g G actC act d hb hS hI B la0 heq hSB hbd
      exact hasPieceDecomposition_of_descent B hb.1.pos hq1
        (fun r hr w hw => growth_zero_of_bound B hbd hr hw) hstep

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
