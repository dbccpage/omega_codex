import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ComponentNorm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.LevelRing

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
open Classical

noncomputable section

namespace PBAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.PB
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

def lpS (n : ℕ) (f : IteratedPowerSeries D.K) : Set ℝ :=
  {c | 0 ≤ c ∧ ∃ T g, D.IsLevelDecomposition₂ n ⊤ f T g ∧ ∀ a ∈ T, D.ga n (g a) ≤ c}

theorem componentNorm_eq_sInf (n : ℕ) (f : IteratedPowerSeries D.K) : D.gn n f = sInf (D.lpS n f) := rfl

theorem levelGaussNorm_nonneg (n : ℕ) (f : IteratedPowerSeries D.K) : 0 ≤ D.ga n f := g2_nonneg (D.r_pos n) (D.ρ_pos n) f

theorem lp_S_bdd (n : ℕ) (f : IteratedPowerSeries D.K) : BddBelow (D.lpS n f) := ⟨0, fun _ hx => hx.1⟩

theorem componentNorm_le_of_decomposition {n : ℕ} {T : Finset (Fin h → ℤ_[p])} {f : IteratedPowerSeries D.K} {g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K}
    (hg : D.IsLevelDecomposition₂ n ⊤ f T g) {c : ℝ} (hc : 0 ≤ c) (h : ∀ a ∈ T, D.ga n (g a) ≤ c) : D.gn n f ≤ c :=
  csInf_le (D.lp_S_bdd n f) ⟨hc, T, g, hg, h⟩

theorem componentNorm_nonneg (n : ℕ) (f : IteratedPowerSeries D.K) : 0 ≤ D.gn n f := Real.sInf_nonneg fun _ hx => hx.1

theorem componentNorm_nonneg_and_spectralNorm_nonneg (n : ℕ) (f : IteratedPowerSeries D.K) : 0 ≤ D.gn n f ∧ 0 ≤ D.sp n f :=
  ⟨D.componentNorm_nonneg n f, Real.iInf_nonneg fun _ => Real.rpow_nonneg (D.componentNorm_nonneg n _) _⟩

theorem lp_cmp {n : ℕ} {T T' : Finset (Fin h → ℤ_[p])} (hT : IsSeparatedModRadius p D.β (D.r n) T) {f : IteratedPowerSeries D.K}
    {g g' : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hg : D.IsLevelDecomposition₂ n ⊤ f T g) (hg' : D.IsLevelDecomposition₂ n ⊤ f T' g') {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ b ∈ T', D.ga n (g' b) ≤ c) : ∀ a ∈ T, D.ga n (g a) ≤ c := by
  intro a ha
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  choose φ hφ using fun a => (hΞ.2 a).exists
  rw [lp_rn_iff] at hg hg'
  obtain ⟨G', hG', hG'b⟩ := D.lp_regroup_to le_top T' id g' hg'.2 Ξ φ (fun i _ => (hφ i).1) (fun i _ => (hφ i).2)
  change D.IsLevelDecomposition₂ n ⊤ (∑ i ∈ T', D.br i * g' i) Ξ G' at hG'
  rw [← hg'.1, lp_rn_iff] at hG'
  set G : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K := fun c => ∑ i ∈ T.filter (fun i => φ i = c), D.br (i - c) * g i with hGd
  have hG1 : f = ∑ c ∈ Ξ, D.br c * G c := by
    rw [hg.1]; exact D.lp_regroup T id g Ξ φ (fun i _ => (hφ i).1)
  have hGP : ∀ c ∈ Ξ, D.lpP n ⊤ (G c) := fun c _ => D.lp_P_sum _ _ fun i hi => by
    obtain ⟨hi', rfl⟩ := Finset.mem_filter.1 hi
    exact D.lp_P_mul (D.levelComponent_bracket le_top (hφ i).2) (hg.2 i hi')
  have h0 : D.IsLevelDecomposition₂ n ⊤ 0 Ξ (fun c => G c - G' c) := by
    rw [lp_rn_iff]
    refine ⟨?_, fun c hc => D.lp_P_sub (hGP c hc) (hG'.2 c hc)⟩
    simp only [mul_sub, Finset.sum_sub_distrib, ← hG1, ← hG'.1, sub_self]
  have heq := D.rep_zero (D.Xi_sep hΞ) h0 (φ a) (hφ a).1
  rw [sub_eq_zero] at heq
  have hsingle : G (φ a) = D.br (a - φ a) * g a := by
    simp only [hGd]
    rw [Finset.sum_eq_single a]
    · intro b hb hba
      obtain ⟨hb', hbe⟩ := Finset.mem_filter.1 hb
      exfalso; apply hba
      refine hT b hb' a ha ?_
      have e1 := (hφ b).2; rw [hbe] at e1
      have := (D.Tn_zero_add_neg_act n).2.1 _ _ e1 ((D.Tn_zero_add_neg_act n).2.2.1 _ (hφ a).2)
      rwa [show b - φ a + -(a - φ a) = b - a by abel] at this
    · intro ha'; exact (ha' (Finset.mem_filter.2 ⟨ha, rfl⟩)).elim
  have := hG'b c hc hb (φ a) (hφ a).1
  rw [← heq, hsingle, D.ga_br_mul (hφ a).2 (hg.2 a ha).1] at this
  exact this

theorem componentNorm_isLUB_of_decomposition {n : ℕ} {T : Finset (Fin h → ℤ_[p])} (hT : IsSeparatedModRadius p D.β (D.r n) T) {f : IteratedPowerSeries D.K}
    {g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hg : D.IsLevelDecomposition₂ n ⊤ f T g) :
    (∀ a ∈ T, D.ga n (g a) ≤ D.gn n f) ∧ ∀ c : ℝ, 0 ≤ c → (∀ a ∈ T, D.ga n (g a) ≤ c) → D.gn n f ≤ c := by
  refine ⟨fun a ha => ?_, fun c hc hb => D.componentNorm_le_of_decomposition hg hc hb⟩
  have hne : (D.lpS n f).Nonempty :=
    ⟨∑ b ∈ T, D.ga n (g b), Finset.sum_nonneg fun b _ => D.levelGaussNorm_nonneg n _, T, g, hg,
      fun b hb => Finset.single_le_sum (fun b _ => D.levelGaussNorm_nonneg n (g b)) hb⟩
  exact le_csInf hne fun c ⟨hc, T', g', hg', hb⟩ => D.lp_cmp hT hg hg' hc hb a ha

theorem exists_decomposition_gaussNorm_le_componentNorm {n : ℕ} {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) :
    ∃ Ξ G, D.IsLevelTransversal n Ξ ∧ D.IsLevelDecomposition₂ n ⊤ f Ξ G ∧ ∀ ξ ∈ Ξ, D.ga n (G ξ) ≤ D.gn n f := by
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  obtain ⟨G, hG⟩ := D.A_rep le_top hΞ hf
  exact ⟨Ξ, G, hΞ, hG, (D.componentNorm_isLUB_of_decomposition (D.Xi_sep hΞ) hG).1⟩

theorem componentNorm_eq_zero_iff {n : ℕ} {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) : D.gn n f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    obtain ⟨Ξ, G, -, hG, hb⟩ := D.exists_decomposition_gaussNorm_le_componentNorm hf
    rw [lp_rn_iff] at hG
    rw [hG.1]
    refine Finset.sum_eq_zero fun ξ hξ => ?_
    have h1 : D.ga n (G ξ) = 0 := le_antisymm (h0 ▸ hb ξ hξ) (D.levelGaussNorm_nonneg n _)
    rw [(g2_eq_zero (D.r_pos n) (D.ρ_pos n) (hG.2 ξ hξ).1).1 h1, mul_zero]
  · rintro rfl
    exact le_antisymm (D.componentNorm_le_of_decomposition (T := ∅) (g := fun _ => 0) ⟨by simp, by simp⟩ le_rfl (by simp))
      (D.componentNorm_nonneg n 0)

theorem lp_S_neg {n : ℕ} {f : IteratedPowerSeries D.K} {c : ℝ} (hc : c ∈ D.lpS n f) : c ∈ D.lpS n (-f) := by
  obtain ⟨hc0, T, g, hg, hb⟩ := hc
  rw [lp_rn_iff] at hg
  refine ⟨hc0, T, fun a => -g a, ?_, fun a ha => ?_⟩
  · rw [lp_rn_iff]
    exact ⟨by rw [hg.1, ← Finset.sum_neg_distrib]; simp [mul_neg], fun a ha => D.lp_P_neg (hg.2 a ha)⟩
  · simp only [PBAtEveryPrime.ga, g2_neg]; exact hb a ha

theorem componentNorm_neg (n : ℕ) (f : IteratedPowerSeries D.K) : D.gn n (-f) = D.gn n f := by
  rw [componentNorm_eq_sInf, componentNorm_eq_sInf]
  congr 1
  ext c
  exact ⟨fun hc => by simpa using D.lp_S_neg hc, D.lp_S_neg⟩

theorem componentNorm_neg_and_spectralNorm_neg (n : ℕ) (f : IteratedPowerSeries D.K) : D.gn n (-f) = D.gn n f ∧ D.sp n (-f) = D.sp n f := by
  refine ⟨D.componentNorm_neg n f, ?_⟩
  unfold PBAtEveryPrime.sp ConstantClassPlane.sp
  congr 1; ext k
  congr 1
  change D.gn n ((-f) ^ (k + 1)) = D.gn n (f ^ (k + 1))
  rw [neg_pow]
  rcases neg_one_pow_eq_or (IteratedPowerSeries D.K) (k + 1) with h1 | h1
  · rw [h1, one_mul]
  · rw [h1, neg_one_mul, D.componentNorm_neg]

end PBAtEveryPrime

end

end AbsoluteGrothendieck.ConstantClassPlane
