import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.AlmostInvariantElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FractionFieldAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.ConvergentDenominators

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PBAtEveryPrime p h} {n : ℕ}

def spectralNormBoundsComponentsAtEveryPrime (D : PBAtEveryPrime p h) (n : ℕ) (CF : ℝ) : Prop := ∀ f T g, D.IsLevelDecomposition₂ n D.F f T g → IsSeparatedModRadius p D.β (D.r n) T →
  ∀ a ∈ T, D.ga n (g a) ≤ CF * D.sp n f

def almostInvariantSmallAtEveryPrime (D : PBAtEveryPrime p h) (n : ℕ) (cR : ℝ) : Prop := ∀ (a : Fin h → ℤ_[p]), ¬ D.InLevelSublattice n a → ∀ g k : IteratedPowerSeries D.K,
  D.IsConvergentOverSubfield n g → D.IsConvergentOverSubfield n k → k ≠ 0 → ∀ ε : ℝ, (∀ σ : D.Γ, D.InLevelSublattice n (D.act σ a - a) →
    D.ga n (D.a2 σ g * D.br (D.act σ a - a) * k - g * D.a2 σ k) ≤ ε * D.ga n k ^ 2) →
  D.ga n g ≤ cR * ε * D.ga n k
variable (hG : spectralNormMultiplicativeAtEveryPrime D n)

theorem almostInvariant_component_le_atEveryPrime {CF ε : ℝ} (hCF : 0 ≤ CF) (hD : spectralNormBoundsComponentsAtEveryPrime D n CF) {Ξ : Finset (Fin h → ℤ_[p])} (hΞ : D.IsLevelTransversal n Ξ)
    {G k : IteratedPowerSeries D.K} {g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hg : D.IsLevelDecomposition₂ n D.F G Ξ g) (hk : D.IsConvergentOverSubfield n k) (hk0 : k ≠ 0)
    (σ : D.Γ) {a0 : Fin h → ℤ_[p]} (ha0 : a0 ∈ Ξ) (h0 : a0 ≠ 0) (hσ : D.InLevelSublattice n (D.act σ a0 - a0))
    {q : bkΦAtEveryPrime hG} (hq : q ∈ convergentFractionSubfieldAtEveryPrime hG)
    (hε : ‖bkσAtEveryPrime hG σ (toLevelFractionFieldAtEveryPrime hG G / toLevelFractionFieldAtEveryPrime hG k) - toLevelFractionFieldAtEveryPrime hG G / toLevelFractionFieldAtEveryPrime hG k - q‖ ≤ ε) :
    D.ga n (D.a2 σ (g a0) * D.br (D.act σ a0 - a0) * k - g a0 * D.a2 σ k) ≤ CF * ε * D.ga n k ^ 2 := by
  obtain ⟨c, d, hc, hd, hd0, rfl⟩ := hq
  have hGA : D.A n D.F G := ⟨Ξ, g, hg⟩
  have hk' := convergent_action_atEveryPrime σ hk
  have hk0' : D.a2 σ k ≠ 0 := fun h => hk0 (a2_zero_atEveryPrime σ h)
  have hx := convergent_mul_atEveryPrime hk hd
  have hy := convergent_mul_atEveryPrime hk' hd
  have hz := convergent_mul_atEveryPrime (convergent_mul_atEveryPrime hk hk') hc
  obtain ⟨u, hu, hu0⟩ := bracket_component_of_fixed_class_atEveryPrime hΞ hg σ hx hy hz ha0 h0 hσ
  have h1 := hD _ _ _ hu (D.Xi_sep hΞ) a0 ha0
  have hA1 := levelRing_mul_atEveryPrime (levelRing_of_convergent_atEveryPrime hx) (levelRing_action_mem_atEveryPrime σ _ hGA)
  have hA2 := levelRing_mul_atEveryPrime (levelRing_of_convergent_atEveryPrime hy) hGA
  have n1 := toLevelFractionField_ne_zero_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hk) hk0
  have n2 := toLevelFractionField_ne_zero_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hk') hk0'
  have n3 := toLevelFractionField_ne_zero_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hd) hd0
  have e1 : toLevelFractionFieldAtEveryPrime hG (k * d * D.a2 σ G - D.a2 σ k * d * G - k * D.a2 σ k * c) =
      toLevelFractionFieldAtEveryPrime hG k * toLevelFractionFieldAtEveryPrime hG (D.a2 σ k) * toLevelFractionFieldAtEveryPrime hG d *
        (bkσAtEveryPrime hG σ (toLevelFractionFieldAtEveryPrime hG G / toLevelFractionFieldAtEveryPrime hG k) - toLevelFractionFieldAtEveryPrime hG G / toLevelFractionFieldAtEveryPrime hG k - toLevelFractionFieldAtEveryPrime hG c / toLevelFractionFieldAtEveryPrime hG d) := by
    rw [toLevelFractionField_sub_atEveryPrime hG (levelRing_sub_atEveryPrime hA1 hA2) (levelRing_of_convergent_atEveryPrime hz), toLevelFractionField_sub_atEveryPrime hG hA1 hA2, toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hx) (levelRing_action_mem_atEveryPrime σ _ hGA),
      toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hy) hGA, toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime (convergent_mul_atEveryPrime hk hk')) (levelRing_of_convergent_atEveryPrime hc), toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hk) (levelRing_of_convergent_atEveryPrime hd),
      toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hk') (levelRing_of_convergent_atEveryPrime hd), toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hk) (levelRing_of_convergent_atEveryPrime hk'), map_div₀, bkσ_j_atEveryPrime hG σ hGA,
      bkσ_j_atEveryPrime hG σ (levelRing_of_convergent_atEveryPrime hk)]
    field_simp
  have hdp := ga_pos_of_T2_atEveryPrime hd.1 hd0
  have hkp := ga_pos_of_T2_atEveryPrime hk.1 hk0
  rw [← norm_toLevelFractionField_atEveryPrime hG (levelRing_sub_atEveryPrime (levelRing_sub_atEveryPrime hA1 hA2) (levelRing_of_convergent_atEveryPrime hz)), e1, norm_mul, norm_mul, norm_mul, norm_toLevelFractionField_of_convergent_atEveryPrime hG hk,
    norm_toLevelFractionField_of_convergent_atEveryPrime hG hk', norm_toLevelFractionField_of_convergent_atEveryPrime hG hd, ga_a2_atEveryPrime, hu0] at h1
  have hY : D.IsConvergentOverSubfield n (D.a2 σ (g a0) * D.br (D.act σ a0 - a0) * k - g a0 * D.a2 σ k) :=
    convergent_sub_atEveryPrime (convergent_mul_atEveryPrime (convergent_mul_atEveryPrime (convergent_action_atEveryPrime σ (hg.2 a0 ha0)) (D.br_OP_and_ga_eq_one n hσ).1) hk) (convergent_mul_atEveryPrime (hg.2 a0 ha0) hk')
  rw [show k * d * (D.br (D.act σ a0 - a0) * D.a2 σ (g a0)) - D.a2 σ k * d * g a0 =
    d * (D.a2 σ (g a0) * D.br (D.act σ a0 - a0) * k - g a0 * D.a2 σ k) by ring] at h1
  have e2 : D.ga n (d * (D.a2 σ (g a0) * D.br (D.act σ a0 - a0) * k - g a0 * D.a2 σ k)) =
      D.ga n d * D.ga n (D.a2 σ (g a0) * D.br (D.act σ a0 - a0) * k - g a0 * D.a2 σ k) :=
    g2_mul (D.r_pos n) (D.ρ_pos n) hd.1 hY.1
  rw [e2] at h1
  refine le_of_mul_le_mul_left (h1.trans ?_) hdp
  calc _ ≤ CF * (D.ga n k * D.ga n k * D.ga n d * ε) := by gcongr
    _ = _ := by ring

theorem exists_convergentFraction_near_of_almostInvariant_atEveryPrime {CF cR : ℝ} (hCF : 0 ≤ CF) (hcR : 0 ≤ cR) (hD : spectralNormBoundsComponentsAtEveryPrime D n CF) (hR : almostInvariantSmallAtEveryPrime D n cR)
    (f : bkΦAtEveryPrime hG) (ε : ℝ) (hε : 0 ≤ ε)
    (hq : ∀ σ, ∃ q ∈ (convergentFractionSubfieldAtEveryPrime hG).toAddSubgroup, ‖bkσAtEveryPrime hG σ f - f - q‖ ≤ ε) :
    ∃ f0 ∈ convergentFractionSubfieldAtEveryPrime hG, ‖f - f0‖ ≤ cR * CF * ε := by
  classical
  obtain ⟨G, k, hGA, hk, hk0, rfl⟩ := exists_convergent_denominator_atEveryPrime hG f
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  obtain ⟨g, hg⟩ := D.A_rep le_rfl hΞ hGA
  obtain ⟨hGe, hO⟩ := bracketRepresentation_iff_atEveryPrime.1 hg
  have hkp := ga_pos_of_T2_atEveryPrime hk.1 hk0
  refine ⟨toLevelFractionFieldAtEveryPrime hG (g 0) / toLevelFractionFieldAtEveryPrime hG k, (convergentFractionSubfieldAtEveryPrime hG).div_mem (toLevelFractionField_mem_convergentFractionSubfield_atEveryPrime hG (hO 0 hΞ.1)) (toLevelFractionField_mem_convergentFractionSubfield_atEveryPrime hG hk), ?_⟩
  have hA : ∀ a ∈ Ξ, D.A n D.F (D.br a * g a) := fun a ha => levelRing_mul_atEveryPrime (D.bracket_mem_levelRing n _ a) (levelRing_of_convergent_atEveryPrime (hO a ha))
  have e : toLevelFractionFieldAtEveryPrime hG G - toLevelFractionFieldAtEveryPrime hG (g 0) = ∑ a ∈ Ξ.erase 0, toLevelFractionFieldAtEveryPrime hG (D.br a * g a) := by
    rw [hGe, toLevelFractionField_sum_atEveryPrime hG _ _ hA, ← Finset.add_sum_erase Ξ _ hΞ.1, D.bracket_zero₂, one_mul, add_sub_cancel_left]
  rw [← sub_div, norm_div, norm_toLevelFractionField_of_convergent_atEveryPrime hG hk, div_le_iff₀ hkp, e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a ha => ?_
  obtain ⟨h0, ha⟩ := Finset.mem_erase.1 ha
  rw [norm_toLevelFractionField_atEveryPrime hG (hA a ha), D.levelSpectralNorm_groupLike_mul a (levelRing_top_of_levelRing_atEveryPrime (levelRing_of_convergent_atEveryPrime (hO a ha))), sp_eq_ga_of_T2_atEveryPrime (hO a ha).1]
  have hT : ¬ D.InLevelSublattice n a := fun hT => h0 (eq_of_mem_representatives_atEveryPrime hΞ ha hΞ.1 (by rwa [sub_zero]))
  have := hR a hT (g a) k (hO a ha) hk hk0 (CF * ε) (fun σ hσ => by
    obtain ⟨q, hq1, hq2⟩ := hq σ
    exact almostInvariant_component_le_atEveryPrime hG hCF hD hΞ hg hk hk0 σ ha h0 hσ hq1 hq2)
  calc _ ≤ _ := this
    _ = _ := by ring

end

end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
