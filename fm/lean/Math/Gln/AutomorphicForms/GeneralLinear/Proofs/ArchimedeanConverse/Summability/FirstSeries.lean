import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Summability.CentralBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GaugeClass.Families

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstSeriesSummability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.UnipotentFamily (part2)
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (scalarMatrix_mul_comm₃)
open GeneralLinearForms.Proofs₂.GaugeClassFamilies (cont_up)

theorem main : ConverseTheoremPreliminaries.St_base → ReductionTheory.St_iw → ConverseTheoremPreliminaries.RankinSelbergUniformGauge → ConverseTheoremPreliminaries.GaugeTorusIntegralConverges → ConverseTheoremPreliminaries.UnfoldingNonnegative → ConverseTheoremPreliminaries.St_L1 → St_blk → WhittakerProductGauge → SphericalWhittakerInvariance → WhittakerSeriesConvergence := by
  intro hb _ hgw hJ hU _ _ hgwF hshK k _ _ _ _ m S a sh w a₁ hUn hS hw ha g
  obtain ⟨hGW, hFam, -⟩ := hgwF k (m + 1) S a sh w hUn hS hw
  set W := ArchimedeanConverse.WhittakerProduct₂ w sh with hWd
  obtain ⟨hac, hGgU⟩ := hgw k m S 1 1 W a₁ hGW hFam ha
  set A : G k (m + 1) → G k m → ℂ := fun o' => rs (fun g => W (g * o')) a₁ with hA
  have hFt : ∀ o', Fam S 1 fun g => W (g * o') := fun o' =>
    ⟨fun x y h0 hv => hFam.1 _ _ (by rw [map_mul, map_mul, h0]) fun v hv' => by rw [map_mul, map_mul, hv v hv'],
      fun y x hy hy' => by
        show W (y * x * o') = _ * W (x * o')
        rw [mul_assoc]; exact hFam.2 y _ hy hy'⟩
  have hAc : ∀ o', Continuous (A o') ∧ IsUnipotentEquivariant₃ 1 (A o') := fun o' =>
    ⟨show Continuous fun h => W (up m.le_succ h * o') * a₁ h from
      (hGW.1.comp ((cont_up m.le_succ).mul continuous_const)).mul hac, part2 hb S 1 m _ a₁ (hFt o') ha⟩
  obtain ⟨a0, Z, h, o₁, hZ, ho₁, hg⟩ := dec hb g
  obtain ⟨h', h1, h2, h3⟩ := exists_component_eq_one_on_finset (hb.cmp k m) S h
  obtain ⟨K, hK0, hK⟩ := cen w sh hw (hshK k (m + 1) 1 S a sh hUn hS).2 a0
  have M := hb.mat (Ad k) (m + 1)
  have Mm := hb.mat (Ad k) m
  set C' : ℝ := ((m + 1 : ℕ) : ℝ) * 1 * 2 with hC'
  have hsum := tsum_iSup_enorm_ne_top_of_uniform_gauge hb hJ hU A C' hGgU hAc h'
  have key : ∀ (γ : G k m) (o : G k (m + 1)), ‖W (uh γ * g * o) * a₁ γ‖ ≤ K * ‖A (o₁ * o) (γ * h')‖ := fun γ o => by
    have hq : IsUnipotentFromRow m (uh γ)⁻¹ := (M.qs m).2.2 _ (((M.up m m.le_succ γ).2.1 m le_rfl).2 (Mm.z0 γ).2.2.2.2.1)
    have hZ' : Uni (uh γ * Z * (uh γ)⁻¹) := by
      have := (M.nor m m (uh γ)⁻¹ Z le_rfl hq hZ).1.1
      rwa [inv_inv] at this
    have e1 : uh γ * g * o = blockScalarDiagonal (m + 1) a0 * (uh γ * Z * (uh γ)⁻¹ * (uh (γ * h) * (o₁ * o))) := by
      rw [hg, map_mul]
      have := scalarMatrix_mul_comm₃ a0 (uh γ)
      simp only [← mul_assoc]
      rw [← this]
      simp only [mul_assoc, inv_mul_cancel_left]
    have e2 : W (uh (γ * h) * (o₁ * o)) = W (uh (γ * h') * (o₁ * o)) := by
      refine hFam.1 _ _ ?_ fun v hv => ?_
      · have : ∀ x : G k m, glInfiniteComponent (uh x) = up m.le_succ (glInfiniteComponent x) := fun x => (M.map _ pinf).2.1 m m.le_succ x
        simp only [map_mul, this, h1]
      · have : ∀ x : G k m, gv v (uh x) = up m.le_succ (gv v x) := fun x => (M.map _ (pv v)).2.1 m m.le_succ x
        simp only [map_mul, this, h3 v hv]
    have e3 : a₁ (γ * h') = a₁ γ := ha.dep _ _ fun v hv => by rw [map_mul, h2 v hv, mul_one]
    show _ ≤ K * ‖W (uh (γ * h') * (o₁ * o)) * a₁ (γ * h')‖
    rw [e3, ← e2, norm_mul, norm_mul, ← mul_assoc, e1]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (hK _).trans (le_of_eq ?_)
    rw [fam_uni hb hFam _ _ hZ']
  have hle : ∀ γ : RationalUnipotentCosets k m, (⨆ o ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1))), ‖W (uh (rat γ.out) * g * o) * a₁ (rat γ.out)‖ₑ) ≤
      ENNReal.ofReal K * ⨆ o' ∈ (BoundedEntriesSet₂ C' : Set (G k (m + 1))), ‖A o' (rat γ.out * h')‖ₑ := fun γ => by
    refine iSup₂_le fun o ho => ?_
    have hoo : o₁ * o ∈ (BoundedEntriesSet₂ C' : Set (G k (m + 1))) := ((hb.om k (m + 1)).mul 1 2 o₁ ho₁).2 o ho
    refine le_trans ?_ (mul_le_mul' le_rfl
      (le_iSup₂ (f := fun o' (_ : o' ∈ (BoundedEntriesSet₂ C' : Set (G k (m + 1)))) => ‖A o' (rat γ.out * h')‖ₑ) _ hoo))
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hK0]
    exact ENNReal.ofReal_le_ofReal (key _ _)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum

end GeneralLinearForms.Proofs₂.FirstSeriesSummability
