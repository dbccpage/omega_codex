import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FourierWhittakerDifference
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Unfolding.SlabPairing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.DualWeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.UnramifiedFactor
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FiniteSeries.CharacterTriviality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.DifferenceOfSumsSecondPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.InverseTransposeChangeOfVariables (comp_tinv_rat_mul_of_invQ integrableOn_slab₂ integrableOn_slab_inverse_transpose)
open GeneralLinearForms.Proofs₂.DualWhittakerFunction (localComponent_invTranspose archComponent_invTranspose lev_tr)
open GeneralLinearForms.Proofs₂.ZetaIntegralOneSide (blockEmbedding_localEmbedding_comm)
open GeneralLinearForms.Proofs₂.AdelicGLUnimodular (invTranspose_map_mul continuous_invTranspose₅)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem tt (hW : InverseTransposeLongWeylRules) (g : G k m) : transposeInverse₃ (transposeInverse₃ g) = g := ((hW (Ad k) m).1 g g).2.1

theorem dual_integrand_transposeInverse (hW : InverseTransposeLongWeylRules) (W : G k (m + 1) → ℂ) (b₁ : G k m → ℂ) (h : G k m) :
    rs (du W) b₁ (transposeInverse₃ h) = W (wl (m + 1) * up m.le_succ h) * b₁ (transposeInverse₃ h) := by
  unfold rs du
  rw [(hW (Ad k) (m + 1)).2.2.2.2.1 m m.le_succ (transposeInverse₃ h), tt hW]

theorem key (hW : InverseTransposeLongWeylRules) (W : G k (m + 1) → ℂ) (a₁ b₁ : G k m → ℂ) (y : G k m) (χ : ℂ) (h1 : ∀ g, W (g * up m.le_succ y) = W g)
    (h2 : ∀ g, a₁ (g * y) = χ * a₁ g) (h3 : ∀ g, b₁ (transposeInverse₃ (g * y)) = χ * b₁ (transposeInverse₃ g)) (g : G k m) :
    DD W a₁ b₁ (g * y) = χ * DD W a₁ b₁ g := by
  have e1 : sumOverUnipotentCosets (rs W a₁) (g * y) = χ * sumOverUnipotentCosets (rs W a₁) g := by
    unfold sumOverUnipotentCosets
    refine (tsum_congr fun γ => ?_).trans tsum_mul_left
    unfold rs
    rw [← mul_assoc, map_mul, h1, h2]; ring
  have e2 : sumOverUnipotentCosets (rs (du W) b₁) (transposeInverse₃ (g * y)) = χ * sumOverUnipotentCosets (rs (du W) b₁) (transposeInverse₃ g) := by
    unfold sumOverUnipotentCosets
    refine (tsum_congr fun γ => ?_).trans tsum_mul_left
    have a1 : rat γ.out * transposeInverse₃ (g * y) = transposeInverse₃ (transposeInverse₃ (rat γ.out) * g * y) := by
      conv_rhs => rw [mul_assoc, invTranspose_map_mul, tt hW]
    have a2 : rat γ.out * transposeInverse₃ g = transposeInverse₃ (transposeInverse₃ (rat γ.out) * g) := by conv_rhs => rw [invTranspose_map_mul, tt hW]
    rw [a1, a2, dual_integrand_transposeInverse hW, dual_integrand_transposeInverse hW, map_mul, ← mul_assoc, h1, h3]; ring
  unfold DD
  rw [e1, e2, mul_sub]

theorem eq_localEmbed_localComponent (C : AdelicGLComponentProperties k m) {v : Pl k} {M : (Ad k)ˣ} {y : G k m} (h : Near {v} 0 M y) : y = finitePlaceEmbedding v (gv v y) := by
  have g1 : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))
  refine C.ext _ _ (by rw [g1, (C.jF v _).1]) fun w => ?_
  by_cases hw : w = v
  · subst hw; rw [(C.jF w _).2.1]
  · rw [(C.jF v _).2.2 w hw]; exact h.2.1 w hw

theorem main : ConverseTheoremPreliminaries.St_base → ReductionTheory.St_right → ReductionTheory.St_trans → GodementJacquet.BandVolumeFinite → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.St_sum → ConverseTheoremPreliminaries.GaugeDominatedZetaHalfPlane → CuspidalOfLocalType → FourierWhittakerDifferenceProperties := by
  intro hb _ _ _ hwl hsum hzt hcu k _ _ _ _ m S W a₁ b₁ u₀ δ ϖ₀ hm hA hA1 hB hB1 hF hK ha hb1 hu₀ hLv hUn hE1 hE2
  have hom := (hb.om k m).lnd
  have hr := hb.right
  have C := hb.cmp k m
  have C' := hb.cmp k (m + 1)
  have hlc : Continuous (lnd : G k m → ℝ) := hom.1
  have hlm : Measurable (lnd : G k m → ℝ) := hlc.measurable
  have hlt : ∀ g : G k m, lnd (transposeInverse₃ g) = -lnd g := GeneralLinearForms.Proofs₂.UnipotentMeasureConjugation.logNormDet_invTranspose (hb.ln k)
  have hlq : ∀ γ (g : G k m), lnd (rat γ * g) = lnd g := fun γ g => by rw [hom.2.1, hom.2.2, zero_add]
  obtain ⟨hcA, hqA⟩ := hsum k m 1 _ hA hA1
  obtain ⟨hcB, hqB⟩ := hsum k m (-1) _ hB hB1
  have hcD : Continuous (DD W a₁ b₁) := hcA.sub (hcB.comp continuous_invTranspose₅)
  have hqD : IsInvariantRationalUnipotentFromRow m (DD W a₁ b₁) := fun γ g hγ => by
    unfold DD
    rw [hqA γ g hγ, comp_tinv_rat_mul_of_invQ _ hqB γ g]
  have wS : ∀ v ∈ S, ∀ x g, W (g * up m.le_succ (finitePlaceEmbedding v x : G k m)) = W g := fun v hv x g => by
    rw [blockEmbedding_localEmbedding_comm]
    refine hF.1 _ _ (by rw [map_mul, (C'.jF v _).1, mul_one]) fun w hw => ?_
    rw [map_mul, (C'.jF v _).2.2 w fun e => hw (e ▸ hv), mul_one]
  have wK : ∀ u ∉ S, ∀ x ∈ KO u m, ∀ g, W (g * up m.le_succ (finitePlaceEmbedding u x : G k m)) = W g := fun u hu x hx g => by
    rw [blockEmbedding_localEmbedding_comm]; exact hK u hu _ (GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact u x hx) g
  have kK : ∀ u ∉ S, ∀ x ∈ KO u m, ∀ g, DD W a₁ b₁ (g * finitePlaceEmbedding u x) = DD W a₁ b₁ g := fun u hu x hx g => by
    have := key hwl W a₁ b₁ (finitePlaceEmbedding u x) 1 (wK u hu x hx)
      (fun g => by rw [one_mul]; exact ha.dep _ _ fun v hv => by rw [map_mul, (C.jF u x).2.2 v fun e => hu (e ▸ hv), mul_one])
      (fun g => by
        rw [one_mul]
        exact hb1.dep _ _ fun v hv => by rw [localComponent_invTranspose hwl, localComponent_invTranspose hwl, map_mul, (C.jF u x).2.2 v fun e => hu (e ▸ hv), mul_one]) g
    rwa [one_mul] at this
  have hEq : HasTypeOnDetOne u₀ δ ϖ₀ (DD W a₁ b₁) := fun u x g hx hd =>
    key hwl W a₁ b₁ (finitePlaceEmbedding u₀ x) _ (wS u₀ hu₀ x) (fun g => hE1 u x g hx hd) (fun g => hE2 u x g hx hd) g
  obtain ⟨σA, hσA⟩ := hzt k m 1 _ hA hA1
  obtain ⟨σB, hσB⟩ := hzt k m (-1) _ hB hB1
  have hLA := integrableOn_slab₂ _ hcA.measurable hlm σA (hσA (σA : ℂ) (by simp)).1
  have hLB := integrableOn_slab₂ _ hcB.measurable hlm σB (hσB (σB : ℂ) (by simp)).1
  have hLI : IntegrableOnDetBands (DD W a₁ b₁) := fun a b => (hLA a b).sub (integrableOn_slab_inverse_transpose hr hlm hlt hlq _ hcB.measurable hqB hLB a b)
  refine ⟨hcD, hcu k m u₀ δ ϖ₀ _ hLv hUn hcD hqD hEq, hLI, kK, ?_⟩
  obtain ⟨M₁, m1, l1⟩ := ha.lev
  obtain ⟨M₂, m2, l2⟩ := hb1.lev
  obtain ⟨M₃, m3, l3⟩ := lev_tr C (T := S) (M := M₂) transposeInverse₃ continuous_invTranspose₅.continuousAt (GeneralLinearForms.Proofs₂.InverseTransposeChangeOfVariables.invTranspose_one_adelic)
    (fun y g1 hy => ⟨by rw [archComponent_invTranspose hwl, g1]; exact Units.ext (by simp [transposeInverse₃]), fun v hv => by
      rw [localComponent_invTranspose hwl, hy v hv]; exact Units.ext (by simp [transposeInverse₃])⟩)
  have n1 : ∀ v, ‖pv v (M₁ * M₃).val‖ ≤ ‖pv v M₁.val‖ := fun v => by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (m3.2.1 v)
  have n3 : ∀ v, ‖pv v (M₁ * M₃).val‖ ≤ ‖pv v M₃.val‖ := fun v => by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (m1.2.1 v)
  refine ⟨M₁ * M₃, GeneralLinearForms.Proofs₂.FiniteSeriesCharacterTriviality.modulus_mul₉ m1 m3, C.lev _ _ _ hcD fun v _ y g hy => ?_⟩
  have ey := eq_localEmbed_localComponent C hy
  by_cases hv : v ∈ S
  · have hS : ∀ M', (∀ v, ‖pv v (M₁ * M₃).val‖ ≤ ‖pv v M'.val‖) → Near (S : Set (Pl k)) 0 M' y := fun M' hM' =>
      ⟨hy.1, fun w hw => hy.2.1 w fun e => hw (by rw [Set.mem_singleton_iff.1 e]; exact hv),
        fun w => ⟨(hy.2.2 w).1, fun a b => ((hy.2.2 w).2 a b).trans (hM' w)⟩⟩
    have := key hwl W a₁ b₁ y 1 (by rw [ey]; exact wS v hv _) (fun g => by rw [one_mul]; exact l1 y g (hS M₁ n1))
      (fun g => by rw [one_mul, invTranspose_map_mul]; exact l2 _ _ (l3 y (hS M₃ n3))) g
    rwa [one_mul] at this
  · rw [ey]; exact kK v hv _ (hy.2.2 v).1 g

end GeneralLinearForms.Proofs₂.DifferenceOfSumsSecondPart
