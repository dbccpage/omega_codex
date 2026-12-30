import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ComponentNormOperations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ComponentNorm

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
open Classical

noncomputable section

namespace PBAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.PB
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

theorem componentNorm_add_le_max {n : ℕ} {f g : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) (hg : D.A n ⊤ g) :
    D.gn n (f + g) ≤ max (D.gn n f) (D.gn n g) := by
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  obtain ⟨G, hG⟩ := D.A_rep le_top hΞ hf
  obtain ⟨G', hG'⟩ := D.A_rep le_top hΞ hg
  have b1 := (D.componentNorm_isLUB_of_decomposition (D.Xi_sep hΞ) hG).1
  have b2 := (D.componentNorm_isLUB_of_decomposition (D.Xi_sep hΞ) hG').1
  rw [lp_rn_iff] at hG hG'
  have hS : D.IsLevelDecomposition₂ n ⊤ (f + g) Ξ (fun ξ => G ξ + G' ξ) := by
    rw [lp_rn_iff]
    exact ⟨by rw [hG.1, hG'.1, ← Finset.sum_add_distrib]; simp only [mul_add],
      fun ξ hξ => D.lp_P_add (hG.2 ξ hξ) (hG'.2 ξ hξ)⟩
  refine D.componentNorm_le_of_decomposition hS (le_max_of_le_left (D.componentNorm_nonneg n f)) fun ξ hξ => ?_
  exact (g2_add (D.r_pos n) (D.ρ_pos n) (hG.2 ξ hξ).1 (hG'.2 ξ hξ).1).trans (max_le_max (b1 ξ hξ) (b2 ξ hξ))

theorem componentNorm_mul_le {n : ℕ} {f g : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) (hg : D.A n ⊤ g) :
    D.gn n (f * g) ≤ D.gn n f * D.gn n g := by
  obtain ⟨Ξ, G, -, hG, b1⟩ := D.exists_decomposition_gaussNorm_le_componentNorm hf
  obtain ⟨Ξ', G', -, hG', b2⟩ := D.exists_decomposition_gaussNorm_le_componentNorm hg
  rw [lp_rn_iff] at hG hG'
  rw [D.lp_mul_expand hG.1 hG'.1]
  obtain ⟨S, H, hH, hb⟩ := D.lp_family le_top (Ξ ×ˢ Ξ') (fun q => q.1 + q.2) (fun q => G q.1 * G' q.2)
    (fun q hq => D.lp_P_mul (hG.2 _ (Finset.mem_product.1 hq).1) (hG'.2 _ (Finset.mem_product.1 hq).2))
  have hC : 0 ≤ D.gn n f * D.gn n g := mul_nonneg (D.componentNorm_nonneg n f) (D.componentNorm_nonneg n g)
  refine D.componentNorm_le_of_decomposition hH hC (hb _ hC fun q hq => ?_)
  have hq' := Finset.mem_product.1 hq
  have e := g2_mul (D.r_pos n) (D.ρ_pos n) (hG.2 _ hq'.1).1 (hG'.2 _ hq'.2).1
  change D.ga n _ = D.ga n _ * D.ga n _ at e
  rw [e]
  exact mul_le_mul (b1 _ hq'.1) (b2 _ hq'.2) (D.levelGaussNorm_nonneg n _) (D.componentNorm_nonneg n f)

theorem lp_sep_single (n : ℕ) : IsSeparatedModRadius p D.β (D.r n) {0} := by
  intro a ha b hb _; rw [Finset.mem_singleton] at ha hb; rw [ha, hb]

theorem lp_rn_single {n : ℕ} {k : IteratedPowerSeries D.K} (hk : T2 (D.r n) (D.ρ n) k) : D.IsLevelDecomposition₂ n ⊤ k {0} (fun _ => k) := by
  rw [lp_rn_iff]; exact ⟨by simp [D.bracket_zero₂], fun _ _ => D.lp_P_top hk⟩

theorem componentNorm_eq_gaussNorm_of_twoVarTate {n : ℕ} {k : IteratedPowerSeries D.K} (hk : T2 (D.r n) (D.ρ n) k) : D.gn n k = D.ga n k :=
  le_antisymm (D.componentNorm_le_of_decomposition (D.lp_rn_single hk) (D.levelGaussNorm_nonneg n k) (by simp))
    ((D.componentNorm_isLUB_of_decomposition (D.lp_sep_single n) (D.lp_rn_single hk)).1 0 (Finset.mem_singleton_self 0))

theorem componentNorm_eq_and_mul {n : ℕ} {k f : IteratedPowerSeries D.K} (hk : T2 (D.r n) (D.ρ n) k) (hf : D.A n ⊤ f) :
    D.gn n k = D.ga n k ∧ D.gn n (k * f) = D.ga n k * D.gn n f := by
  refine ⟨D.componentNorm_eq_gaussNorm_of_twoVarTate hk, ?_⟩
  obtain ⟨Ξ, G, hΞ, hG, b1⟩ := D.exists_decomposition_gaussNorm_le_componentNorm hf
  have hG0 := hG
  rw [lp_rn_iff] at hG
  have hS : D.IsLevelDecomposition₂ n ⊤ (k * f) Ξ (fun ξ => k * G ξ) := by
    rw [lp_rn_iff]
    refine ⟨by rw [hG.1, Finset.mul_sum]; exact Finset.sum_congr rfl fun ξ _ => by ring,
      fun ξ hξ => D.lp_P_mul (D.lp_P_top hk) (hG.2 ξ hξ)⟩
  have hm : ∀ ξ ∈ Ξ, D.ga n (k * G ξ) = D.ga n k * D.ga n (G ξ) :=
    fun ξ hξ => g2_mul (D.r_pos n) (D.ρ_pos n) hk (hG.2 ξ hξ).1
  have hk0 := D.levelGaussNorm_nonneg n k
  apply le_antisymm
  · exact D.componentNorm_le_of_decomposition hS (mul_nonneg hk0 (D.componentNorm_nonneg n f)) fun ξ hξ => by
      rw [hm ξ hξ]; exact mul_le_mul_of_nonneg_left (b1 ξ hξ) hk0
  · have b2 := (D.componentNorm_isLUB_of_decomposition (D.Xi_sep hΞ) hS).1
    rcases hk0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; exact D.componentNorm_nonneg n _
    · rw [mul_comm, ← le_div_iff₀ hpos]
      refine (D.componentNorm_isLUB_of_decomposition (D.Xi_sep hΞ) hG0).2 _ (div_nonneg (D.componentNorm_nonneg n _) hk0) fun ξ hξ => ?_
      rw [le_div_iff₀ hpos, mul_comm, ← hm ξ hξ]; exact b2 ξ hξ

theorem componentNorm_bracket_mul_le {n : ℕ} (a : Fin h → ℤ_[p]) {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) :
    D.gn n (D.br a * f) ≤ D.gn n f := by
  obtain ⟨Ξ, G, -, hG, b1⟩ := D.exists_decomposition_gaussNorm_le_componentNorm hf
  rw [lp_rn_iff] at hG
  have he : D.br a * f = ∑ ξ ∈ Ξ, D.br (a + ξ) * G ξ := by
    rw [hG.1, Finset.mul_sum]; exact Finset.sum_congr rfl fun ξ _ => by rw [D.bracket_add₃]; ring
  rw [he]
  obtain ⟨S, H, hH, hb⟩ := D.lp_family le_top Ξ (fun ξ => a + ξ) G hG.2
  exact D.componentNorm_le_of_decomposition hH (D.componentNorm_nonneg n f) (hb _ (D.componentNorm_nonneg n f) b1)

theorem componentNorm_bracket_mul {n : ℕ} (a : Fin h → ℤ_[p]) {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) : D.gn n (D.br a * f) = D.gn n f := by
  refine le_antisymm (D.componentNorm_bracket_mul_le a hf) ?_
  have h1 : D.A n ⊤ (D.br a * f) := D.lp_A_mul le_top (D.bracket_mem_levelRing n ⊤ a) hf
  have := D.componentNorm_bracket_mul_le (-a) h1
  rwa [← mul_assoc, ← D.bracket_add₃, neg_add_cancel, D.bracket_zero₂, one_mul] at this

end PBAtEveryPrime

end

end AbsoluteGrothendieck.ConstantClassPlane
