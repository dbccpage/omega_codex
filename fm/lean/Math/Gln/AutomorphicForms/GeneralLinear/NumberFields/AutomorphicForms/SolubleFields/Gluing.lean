import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.WhittakerSeries
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Gauge

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)

namespace Gluing
open GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.WhittakerSeriesGluing (modulus_mul₄ exM)
variable {k : Type} [Field k] [NumberField k]

theorem deeper (S : Finset (Pl k)) {M₁ M₂ : (Ad k)ˣ} (h₁ : IsModulus₂ S M₁) (h₂ : IsModulus₂ S M₂) : ∃ M : (Ad k)ˣ, IsModulus₂ S M ∧ (∀ v ∈ S, ‖pv v M.val‖ < 1) ∧
    (∀ v, ‖pv v M.val‖ ≤ ‖pv v M₁.val‖) ∧ ∀ v, ‖pv v M.val‖ ≤ ‖pv v M₂.val‖ := by
  obtain ⟨M₀, h₀, l₀⟩ := exM (s_converseTheoremPreliminaries_St_base.bas k) S 1 one_pos
  refine ⟨M₀ * M₁ * M₂, modulus_mul₄ (modulus_mul₄ h₀ h₁) h₂, fun v hv => ?_, fun v => ?_, fun v => ?_⟩ <;>
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, norm_mul, norm_mul]
  · rw [mul_assoc]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (h₁.2.1 v) (norm_nonneg _) (h₂.2.1 v))).trans_lt (l₀ v hv).1
  · exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (h₂.2.1 v)).trans (mul_le_of_le_one_left (norm_nonneg _) (h₀.2.1 v))
  · exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (h₀.2.1 v) (norm_nonneg _) (h₁.2.1 v))

variable [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k} (D : Data E r)

theorem fin (sh : G k (r + 1) → ℂ) (f) (g κ : G k (r + 1)) (h : glInfiniteComponent κ = 1) :
    D.W sh f (g * κ) = (∏ w, Wf E.μ 1 (D.β w) (f w) (gA E.A w g)) * sh (g * κ) := by
  simp only [Data.W, gA, MonoidHom.comp_apply, map_mul, h, map_one, mul_one]

theorem fx {W} (hW : W ∈ D.family) : ArchimedeanConverse.IsRightFixedAtFinitePlaces D.S W := by
  obtain ⟨sh, f, hs, -, rfl⟩ := hW
  intro κ g h0 h1
  rw [fin D sh f g κ h0, (s_ArchimedeanConverse_St_shK k _ 1 D.S D.b sh D.unr hs).1 κ g h1]
  rfl

theorem hkW {W} (hW : W ∈ D.family) {v : Pl k} (hv : v ∉ D.S) : ∃ l : ℂ, ∀ ϖ, Unif v ϖ → ∀ g, hecke v (blockScalarDiagonal 1 ϖ) W g = l * W g := by
  obtain ⟨sh, f, hs, -, rfl⟩ := hW
  refine ⟨√(q v) ^ (1 * (r + 1 - 1)) * (D.b v).esymm 1, fun ϖ hϖ g => ?_⟩
  have hf := GeneralLinearForms.Proofs₂.KernelConvolutionRules.orbit_finite symmetric_functions_aux_one (show 1 ≤ r + 1 by omega) hϖ
  have := (hs.sat v hv).1.2.2 ϖ hϖ 1 (by omega) g
  unfold hecke at this ⊢
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at this ⊢
  simp only [fin D sh f g _ ((s_converseTheoremPreliminaries_St_base.cmp k (r + 1)).jF v _).1]
  rw [← Finset.mul_sum, this, Data.W]
  ring

theorem fam {W} (hW : W ∈ D.family) : ConverseTheoremPreliminaries.Fam D.S 1 W := ((s_gauge D W hW).2.2.2.1 W ⟨1, by simp only [mul_one]⟩).2

end Gluing

theorem weightedGluing_holds {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k} (D : Data E r) : WeightedGluing D := by
  intro a a' ⟨ha, hb, H⟩ W hW
  obtain ⟨tr, ce, -, ga, -⟩ := s_gauge D W hW
  have hF := Gluing.fam D hW
  have hg : ∀ g, IsDominatedByGauge D.S fun x => W (x * g) := fun g => (ga _ ⟨g, rfl⟩).1
  obtain ⟨M₁, h₁, i₁⟩ := Gluing.exists_whittakerSeries_mirabolic_invariant ha hF
  obtain ⟨M₂, h₂, i₂⟩ := Gluing.exists_dualSeries_row_invariant hb hF
  obtain ⟨M, hM, lt, l₁, l₂⟩ := Gluing.deeper D.S h₁ h₂
  refine ⟨Gluing.cont ha hF hg, ⟨M, hM, lt, Gluing.fxA (Gluing.fx D hW), Gluing.fxB (Gluing.fx D hW), fun z => Gluing.cen z (ce z),
    fun p hq hc => i₁ p hq (Proofs₂.WhittakerSeriesGluing.cong_mono subset_rfl (fun v _ => l₁ v) hc),
    fun c hc => i₂ c fun v hv i => (hc v hv i).trans (l₂ v), fun h x => ?_⟩, fun v hv => ?_⟩
  · simpa only [uw, ub, mul_assoc] using Gluing.agree ha hb (Gluing.fam D (tr x)) (H _ (tr x)) h
  · obtain ⟨l, hl⟩ := Gluing.hkW D hW hv
    exact ⟨l, fun ϖ hϖ => Gluing.hk ha hF hg (Proofs₂.KernelConvolutionRules.orbit_finite Main.Top.symmetric_functions_aux_one (by omega) hϖ) (hl ϖ hϖ)⟩

end GeneralLinearForms.OneLevel
