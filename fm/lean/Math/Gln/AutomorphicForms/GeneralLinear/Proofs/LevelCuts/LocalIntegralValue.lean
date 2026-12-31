import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.ColumnCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelCutLocalIntegralValue
open GeneralLinearForms.Proofs₂.TestMeasureDualVanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (transposeInv_mul₆ transposeInv_transposeInv₇ transposeInv_scalarBlock transposeInv_inv₄ mem_maximalCompact_iff_transposeInv_mem)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (sup_jFin act_single)
open GeneralLinearForms.Proofs₂.TranslateConvolution (act_cont)

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_f1 → SymmetricFunctions.LocalIwasawaDecomposition₃ → EisensteinSums.MirabolicCoefficientProperties → GammaMultiplicativity.WhittakerOfDualFunction → ArchimedeanConverse.UnipotentRadicalInvarianceExtends → LevelCuts.St_muZ := by
  intro hb _ hiwa hcoC _ hjqX k _ _ _ _ m S u₀ M X χ M₁ μX M' hu hMX hMeanStatement Θ hΘc hΘi hΘl ν _ p hp0 hpm g hg
  have hco1 := hb.co1
  have hpsi := hb.psi
  have havg := hb.avg
  have hmat := hb.mat
  have hcmp := hb.cmp
  have hbas := hb.bas
  have hpn : p ≤ m + 1 := hpm.trans m.le_succ
  show ColumnZeroCoefficient p (act μX (act ν Θ) ∘ transposeInverse₃) g = 0
  set Θ' : G k (m + 1) → ℂ := Θ ∘ transposeInverse₃ with hΘ'
  have hc' : Continuous Θ' := hΘc.comp (hb.unimodular₂ k (m + 1)).2.1
  have hi' : IsInvariantRationalUnipotentFromRow (m + 1) Θ' := fun γ x _ => by
    show Θ (transposeInverse₃ (rat γ * x)) = Θ (transposeInverse₃ x)
    have e : transposeInverse₃ (rat γ : G k (m + 1)) = rat (transposeInverse₃ γ) := Units.ext (by ext a b; rfl)
    rw [transposeInv_mul₆, e]
    exact hΘi _ _ ((hmat k (m + 1)).z0 _).2.2.2.2.1
  have hl' : Lev Set.univ M Θ' := GeneralLinearForms.Proofs₂.SmoothedTranslates.lev_comp_inverseTranspose hbas hcmp hΘl
  set μ' := μX.mapDomain (transposeInverse₃ : G k (m + 1) → G k (m + 1)) with hμ'
  set ν' := ν.mapDomain (transposeInverse₃ : G k (m + 1) → G k (m + 1)) with hν'
  have hΦ : act μX (act ν Θ) ∘ transposeInverse₃ = act μ' (act ν' Θ') := by rw [act_comp_transposeInverse, act_comp_transposeInverse]
  have hcν : Continuous (act ν' Θ') := act_cont ν' hc'
  have hcΦ : Continuous (act μ' (act ν' Θ')) := act_cont μ' hcν
  set Ξ := ColumnZeroCoefficient p Θ' with hΞ
  have hP : ColumnZeroCoefficient p (act μ' (act ν' Θ')) = act μ' (act ν' Ξ) := by
    rw [op_act hpsi havg p μ' hcν, op_act hpsi havg p ν' hc']
  have lift : ∀ L : G k (m + 1), (∀ x, Ξ (L * x) = Ξ x) → ∀ x, act μ' (act ν' Ξ) (L * x) = act μ' (act ν' Ξ) x :=
    fun L h => act_left μ' (act_left ν' h)
  have invariantZ : ∀ z x, IsUnipotentTrivialColumns₂ p z → sup p z = 0 → Ξ (z * x) = Ξ x := fun z x h1 h2 =>
    columnZeroCoefficient_mul_left hpsi hmat havg hcoC p hpn hc' hi' z x h1 h2
  obtain ⟨t, c, hc1, ht1, ht2, hpar⟩ := hMX.par u₀ hu p hp0 hpm
  have hpos : 0 < ‖pv u₀ M.val‖ := norm_pos_iff.mpr ((M.isUnit.map (pv u₀)).ne_zero)
  set ε₀ := max ‖t.val - 1‖ (min ‖pv u₀ M.val‖ (1 / 2)) with hε
  have invd : ∀ x, Ξ (finitePlaceEmbedding u₀ (blockScalarDiagonal p t) * x) = Ξ x := fun x =>
    hjqX k u₀ (m + 1) p ε₀ Ξ (lt_max_of_lt_right (lt_min hpos (by norm_num)))
      (max_lt ht2 (min_lt_of_right_lt (by norm_num)))
      (fun y x => invariantZ _ _ (zs_localEmbed hbas hcmp u₀ p (zs_and_superdiagonal_blockUnipotent y).1)
        (by rw [sup_jFin hbas hcmp hmat, (zs_and_superdiagonal_blockUnipotent y).2]; exact Prod.ext rfl (RestrictedProduct.single_zero ..)))
      (fun y hy he x => op_lev hco1 p M hl' _ _
        (near_j hcmp u₀ M y hy fun a b => (he a b).trans (max_le ht1 (min_le_left _ _))))
      t x (le_max_left _ _)
  rw [hΦ]
  set P := ColumnZeroCoefficient p (act μ' (act ν' Θ')) with hPd
  have Pz : ∀ z x, IsUnipotentTrivialColumns₂ p z → sup p z = 0 → P (z * x) = P x := fun z x h1 h2 => by
    rw [hP]; exact lift z (fun x => invariantZ z x h1 h2) x
  have Pd : ∀ x, P (finitePlaceEmbedding u₀ (blockScalarDiagonal p t) * x) = P x := fun x => by
    rw [hP]; exact lift _ invd x
  have Pd' : ∀ x, P (finitePlaceEmbedding u₀ (blockScalarDiagonal p t⁻¹) * x) = P x := fun x => by
    rw [← Pd (finitePlaceEmbedding u₀ (blockScalarDiagonal p t⁻¹) * x), ← mul_assoc, ← map_mul, partialScalar_inv₂, mul_inv_cancel, map_one, one_mul]
  have Pχ : ∀ x ∈ X, ∀ y, P (y * transposeInverse₃ (uh x)) = χ x * P y := fun x hx y => by
    rw [hPd, ← columnZeroCoefficient_rightTranslate hco1]
    have e : (fun z => act μ' (act ν' Θ') (z * transposeInverse₃ (uh x))) = act (Finsupp.single 1 (χ x)) (act μ' (act ν' Θ')) := by
      funext z
      rw [act_single, mul_one, ← hΦ]
      show act μX (act ν Θ) (transposeInverse₃ (z * transposeInverse₃ (uh x))) = χ x * act μX (act ν Θ) (transposeInverse₃ z)
      rw [transposeInv_mul₆, transposeInv_transposeInv₇]
      exact hMeanStatement.2.2 _ ‹_› x hx _
    rw [e, op_act hpsi havg p _ hcΦ, act_single, mul_one]
  obtain ⟨k₀, hk₀, V, hV1, hV2, hmv⟩ := move hbas hcmp hmat hiwa u₀ p hpm t⁻¹ g hg
  have ho : transposeInverse₃ k₀ ∈ KO u₀ m := (mem_maximalCompact_iff_transposeInv_mem (hcmp k m) k₀).1 hk₀
  obtain ⟨hx0, hχ0⟩ := hpar (transposeInverse₃ k₀) ho
  have e0 : transposeInverse₃ (uh (finitePlaceEmbedding u₀ ((transposeInverse₃ k₀)⁻¹ * blockScalarDiagonal p t * transposeInverse₃ k₀))) = uh (finitePlaceEmbedding u₀ (k₀⁻¹ * blockScalarDiagonal p t⁻¹ * k₀)) := by
    rw [GeneralLinearForms.Proofs₂.LongWeylElement.invTranspose_blockEmbed, GeneralLinearForms.Proofs₂.GoodIntegrandPeriodBound.inverseTranspose_finiteEmbedding hcmp, transposeInv_mul₆, transposeInv_mul₆, transposeInv_inv₄, transposeInv_transposeInv₇, transposeInv_scalarBlock, partialScalar_inv₂]
  have h1 := Pχ _ hx0 g
  rw [e0, hmv, Pz V _ hV1 hV2, Pd', hχ0] at h1
  have h2 : (c - 1) * P g = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hc1)

end GeneralLinearForms.Proofs₂.LevelCutLocalIntegralValue
