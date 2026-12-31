import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.ActionBound
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.PrimitiveElement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.Trace
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.StableSpan
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.TraceAlgebraic
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.LagrangeInterpolation

noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory

theorem T7_Cl_t7_of (hG0 : G0) (hG1 : G1) (hT3 : T3) : T7 := by
  intro l _ n _ _ k K V v hV i
  obtain ⟨_, _, hG0c3, hG0c4, hG0c5⟩ := hG0 l
  obtain ⟨k', hkk', hnorm, T, hT⟩ := hG0c5 k
  obtain ⟨TH, hTH⟩ := T7_C_reps k' T hT
  have hGk : ∀ σ, IsIsometryFixingField k' σ → IsIsometryFixingField k σ := fun σ h => ⟨h.1, fun a ha => h.2 a (hkk' ha)⟩
  have hfix : ∀ g, IsCyclotomicKernelElement k' g → ∀ j, g (v j) = v j := by
    intro g hg j
    obtain ⟨_, hle, hmv⟩ := hV g (hGk g hg.1)
    rw [hg.2, sub_self, norm_zero, mul_zero] at hle
    have h1 : V g = 1 := by
      ext a b
      have := hle a b
      rw [norm_le_zero_iff, Matrix.sub_apply, sub_eq_zero] at this
      exact this
    have := congrFun hmv j
    rw [h1, Matrix.one_mulVec] at this
    exact this
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hγ : ∀ δ > (0 : ℝ), ∃ (γ : Au l) (N : ℕ) (L : ℝ) (R : ℂ_[l] → ℂ_[l]), IsIsometryFixingField k' γ ∧ Prj γ N L R ∧
      (∀ a ∈ PadicCyclotomicLayer l N, γ a = a) ∧ 0 ≤ L ∧ L ≤ (l : ℝ) ^ (2 : ℝ) ∧ (∀ j, ‖γ (v j) - v j‖ ≤ δ) ∧
      ∀ x ∈ Submodule.span k'.1 (Set.range v), γ x ∈ Submodule.span k'.1 (Set.range v) := by
    intro δ hδ
    obtain ⟨N1, hN1⟩ := T7_Z_gamma hG1 l k'
    set S := ∑ j, ‖v j‖ with hSdef
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
    have hc : 0 < |K| * S + 1 := by positivity
    have hq0 : 0 < (l : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have hq1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
    obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (div_pos hδ hc) hq1
    set ν := max n0 (max N1 2) with hνdef
    have hν2 : 2 ≤ ν := le_trans (le_max_right _ _) (le_max_right _ _)
    obtain ⟨γ, hγk, hγchi⟩ := hN1 ν (le_trans (le_max_left _ _) (le_max_right _ _))
    obtain ⟨R, hR⟩ := hT3 l ν ν γ hν2 le_rfl hγk.1 hγchi
    obtain ⟨hVk, hle, hmv⟩ := hV γ (hGk γ hγk)
    refine ⟨γ, ν, _, R, hγk, hR, ((hG0c4 ν).2 γ hγk.1).mpr (le_of_eq hγchi),
      Real.rpow_nonneg (Nat.cast_nonneg _) _, prime_rpow_div_le_sq l ν (by omega), ?_, ?_⟩
    · intro j
      have hm := T7_Z_move γ hγk.1 (V γ) v (K * ‖chi γ - 1‖) (by convert hle) hmv j
      rw [hγchi, ← inv_pow] at hm
      have hx0 : 0 ≤ (l : ℝ)⁻¹ ^ ν := pow_nonneg hq0.le _
      have hxle : (l : ℝ)⁻¹ ^ ν ≤ (l : ℝ)⁻¹ ^ n0 := pow_le_pow_of_le_one hq0.le hq1.le (le_max_left _ _)
      have h1 : K * (l : ℝ)⁻¹ ^ ν * S ≤ |K| * S * (l : ℝ)⁻¹ ^ ν := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) hx0) hS0
        linarith
      have h2 : (|K| * S + 1) * (l : ℝ)⁻¹ ^ n0 < δ := by
        rw [lt_div_iff₀ hc] at hn0; linarith
      have h3 : |K| * S * (l : ℝ)⁻¹ ^ ν ≤ (|K| * S + 1) * (l : ℝ)⁻¹ ^ n0 := by
        have : |K| * S * (l : ℝ)⁻¹ ^ ν ≤ (|K| * S + 1) * (l : ℝ)⁻¹ ^ ν := by nlinarith
        exact this.trans (mul_le_mul_of_nonneg_left hxle hc.le)
      linarith
    · exact span_stable_of_mulVec_eq k' γ hγk.2 v (V γ) (fun a b => hkk' (hVk a b)) hmv
  have halg := isAlgebraic_sum_conjugates_of_mem_span k' hnorm TH hTH v hfix _ hγ
  have : FiniteDimensional ℚ_[l] k'.1 := k'.2
  have : Algebra.IsAlgebraic ℚ_[l] k'.1 := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨θ, hθK, hagree⟩ := T7_Y_prim k'.1
  have hθalg : ∀ τ ∈ TH, IsAlgebraic ℚ_[l] (τ θ) := by
    intro τ hτ
    have hm : τ θ ∈ k'.1 := hnorm τ (hTH.1 τ hτ).1 θ hθK
    exact IntermediateField.isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic (⟨τ θ, hm⟩ : k'.1))
  have hinj : ∀ τ₁ ∈ TH, ∀ τ₂ ∈ TH, τ₁ θ = τ₂ θ → τ₁ = τ₂ := by
    intro τ₁ h₁ τ₂ h₂ he
    have i₁ := (hTH.1 τ₁ h₁).1
    have i₂ := (hTH.1 τ₂ h₂).1
    have hag := hagree τ₁ τ₂ (hG0c3 τ₁ i₁).1 (hG0c3 τ₂ i₂).1 he
    have g1 : IsIsometryFixingField k' (τ₁⁻¹ * τ₂) := by
      refine ⟨T7_C_iso_mul (T7_C_iso_inv i₁) i₂, fun a ha => ?_⟩
      rw [T2a_mul_apply, ← hag a ha, ← T2a_mul_apply, inv_mul_cancel]; rfl
    have g2 : IsIsometryFixingField k' (τ₂⁻¹ * τ₂) := by
      rw [inv_mul_cancel]; exact ⟨fun z => rfl, fun a _ => rfl⟩
    exact (hTH.2 τ₂ (hTH.1 τ₂ h₂)).unique ⟨h₁, g1⟩ ⟨h₂, g2⟩
  have hs : ∀ a < TH.card, IsAlgebraic ℚ_[l] (∑ τ ∈ TH, τ θ ^ a * τ (v i)) := by
    intro a _
    have hmem : θ ^ a * v i ∈ Submodule.span k'.1 (Set.range v) :=
      Submodule.smul_mem _ (⟨θ ^ a, pow_mem hθK a⟩ : k'.1) (Submodule.subset_span ⟨i, rfl⟩)
    have := halg _ hmem
    simpa only [map_mul, map_pow] using this
  have h1H : IsIsometricChiTrivial (1 : Au l) := ⟨fun z => rfl, T2a_chi_one⟩
  obtain ⟨τ0, ⟨hτ0, hτ0g⟩, _⟩ := hTH.2 1 h1H
  rw [mul_one] at hτ0g
  have hal := isAlgebraic_of_twisted_sums_via_lagrange TH τ0 hτ0 θ (v i) hθalg hinj hs
  have hH : IsCyclotomicKernelElement k' τ0⁻¹ := ⟨hτ0g, (isIsometricChiTrivial_inv (hTH.1 τ0 hτ0)).2⟩
  have hfv := hfix _ hH i
  have : τ0 (v i) = v i := by
    conv_lhs => rw [← hfv]
    rw [← T2a_mul_apply, mul_inv_cancel]; rfl
  rwa [this] at hal

end PadicSections.G.SectionDatumSenTheory
