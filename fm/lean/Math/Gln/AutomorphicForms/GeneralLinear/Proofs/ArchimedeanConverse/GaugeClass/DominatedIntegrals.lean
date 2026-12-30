import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GaugeClass.Fubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.LocalZetaEquation.FourierSchwartz
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GroupIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DominatedFamilyIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.L_j35

variable {n : ℕ}

theorem kd_comp_mul_left {κ : ℝˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity κ) (a : ℝˣ) : IsRapidDecayAtZeroAndInfinity fun t => κ (a * t) := by
  refine ⟨hk.1.comp (continuous_const.mul continuous_id), fun σ => ?_⟩
  obtain ⟨C, hC⟩ := hk.2 σ
  refine ⟨C * md a.val ^ σ, fun t => ?_⟩
  have e : md (a * t).val = md a.val * md t.val := by unfold md; rw [Units.val_mul, norm_mul, mul_pow]
  have := hC (a * t)
  rwa [e, Real.mul_rpow (by unfold md; positivity) (by unfold md; positivity), ← mul_assoc] at this

variable {k : Type} [Field k] [NumberField k]

theorem fc [AdeleTopologyProperties k] : FirstCountableTopology (G k n) := by
  have h1 : FirstCountableTopology (Matrix (Fin n) (Fin n) (Ad k)) := (inferInstance : FirstCountableTopology (Fin n → Fin n → Ad k))
  have h2 : FirstCountableTopology (Matrix (Fin n) (Fin n) (Ad k))ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.firstCountableTopology
  exact Units.isEmbedding_embedProduct.isInducing.firstCountableTopology

theorem mgW [AdeleTopologyProperties k] (Ht : AdelicHeightRules k n) {X : Type} [MeasurableSpace X] (ν : Measure X) (F : X → G k n → ℂ) (V : X → ℝ) (r : ℕ)
    (hc : ∀ x, Continuous (F x)) (hm : ∀ g, Measurable fun x => F x g) (hb : ∀ x g, ‖F x g‖ ≤ V x * GodementJacquet.hh g ^ r) (hV0 : ∀ x, 0 ≤ V x)
    (hV : Integrable V ν) : GodementJacquet.HasModerateGrowthOfOrder r fun g => ∫ x, F x g ∂ν := by
  have := fc (k := k) (n := n)
  refine ⟨continuous_iff_continuousAt.2 fun g0 => ?_, ∫ x, V x ∂ν, fun g => ?_⟩
  · refine continuousAt_of_dominated (F := fun g x => F x g) (bound := fun x => V x * (GodementJacquet.hh g0 + 1) ^ r)
      (Eventually.of_forall fun g => (hm g).aestronglyMeasurable) ?_ (hV.mul_const _) (ae_of_all _ fun x => (hc x).continuousAt)
    have hU : ∀ᶠ g in 𝓝 g0, GodementJacquet.hh g < GodementJacquet.hh g0 + 1 := Ht.cont.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hU] with g hg
    refine ae_of_all _ fun x => le_trans (hb x g) (mul_le_mul_of_nonneg_left ?_ (hV0 x))
    exact pow_le_pow_left₀ (le_trans zero_le_one (Ht.one g).1) hg.le r
  · rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hV.mul_const _) (ae_of_all _ fun x => hb x g)

theorem main : AdelicAnalysis.St_cmp → GodementJacquet.St_ht → ArchimedeanWhittakerIntegrals.St_gi → ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → ArchimedeanConverse.ModerateGrowthAlongRealPlace → ArchimedeanConverse.GodementJacquetEquationOfIntegral := by
  intro _ hht hgi hkl _ hlgA k _ _ _ _ A n τ L X _ ν F V r _ hF hm hb hV
  have Ht := hht k n
  have hV0 : ∀ x, 0 ≤ V x := fun x => by
    by_contra h
    have hp : 0 < GodementJacquet.hh (1 : G k n) ^ r := pow_pos (lt_of_lt_of_le one_pos (Ht.one 1).1) r
    have := mul_neg_of_neg_of_pos (not_le.1 h) hp
    linarith [norm_nonneg (F x 1), hb x 1]
  have hLG0 : GodementJacquet.LG (jA A τ) (fun g : G k n => ((GodementJacquet.hh g ^ r : ℝ) : ℂ)) := hlgA k A n τ r _
    ⟨continuous_ofReal.comp (Ht.cont.pow r), 1, fun g => by
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (le_trans zero_le_one (Ht.one g).1) r), one_mul]⟩
  refine ⟨hlgA k A n τ r _ (mgW Ht ν F V r (fun x => (hF x).2) hm hb hV0 hV), fun i k₀ hk₀ a Ψ g => ?_⟩
  obtain ⟨c₀, _, hK⟩ := hkl ℝ volume inferInstance
  obtain ⟨hKL, hKR, -⟩ := hK i k₀ hk₀ L
  obtain ⟨Ψ', hΨ'⟩ := GeneralLinearForms.Proofs₂.LocalZetaEquation.fmS (n := n) (volume : Measure ℝ) Ψ
  have cval : Continuous fun x : GL (Fin n) ℝ => (x.val : Mx n ℝ) := Units.continuous_val
  have cdt : Continuous fun x : GL (Fin n) ℝ => dt x := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.continuous_detUnit₄
  have cmd : ∀ ρ : ℝ, Continuous fun x : GL (Fin n) ℝ => ((md (dt x).val ^ ρ : ℝ) : ℂ) := fun ρ => by
    refine continuous_ofReal.comp (Continuous.rpow_const ?_ fun x => Or.inl ?_)
    · unfold md; exact (continuous_norm.comp (Units.continuous_val.comp cdt)).pow _
    · unfold md; exact (pow_pos (norm_pos_iff.2 (dt x).ne_zero) _).ne'
  have cj : ∀ x, Continuous fun y : GL (Fin n) ℝ => F x (g * jA A τ y) := fun x => by
    obtain ⟨r', h⟩ := (hF x).1.1
    exact (h g).1
  obtain ⟨-, -, -, -, h1⟩ := hgi ℝ volume inferInstance n (G k n) (jA A τ) _ hLG0 (((n : ℝ) - 1) / 2) Ψ g
  obtain ⟨-, -, -, -, h2⟩ := hgi ℝ volume inferInstance n (G k n) (jA A τ) _ hLG0 (((n : ℝ) + 1) / 2) Ψ' g
  have s1 := swap ν (fun x y => F x (g * jA A τ y)) V (fun y => GodementJacquet.hh (g * jA A τ y) ^ r)
    (fun y => Ψ y.val * leftListKernel volume i k₀ L (a * dt y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ))
    (((Ψ.continuous.comp cval).mul (hKL.1.comp (continuous_const.mul cdt))).mul (cmd _)) cj (fun y => hm _) hV0 (fun x y => hb x _) hV
    (by convert (h1 _ (kd_comp_mul_left hKL a)).1 using 2; ring)
  have s2 := swap ν (fun x y => F x (g * jA A τ y⁻¹)) V (fun y => GodementJacquet.hh (g * jA A τ y⁻¹) ^ r)
    (fun y => Ψ' y.val * rightListKernel volume i k₀ L (a / dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ))
    (((Ψ'.continuous.comp cval).mul (hKR.1.comp (continuous_const.div' cdt))).mul (cmd _)) (fun x => (cj x).comp continuous_inv)
    (fun y => hm _) hV0 (fun x y => hb x _) hV
    (by convert (h2 _ (kd_comp_mul_left hKR a)).2 using 2; rw [div_eq_mul_inv]; ring)
  have l1 : ∀ w : G k n → ℂ, GeneralLinearIntegral volume (fun x => Ψ x.val * w (g * jA A τ x) * leftListKernel volume i k₀ L (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) =
      GeneralLinearIntegral volume (fun y => Ψ y.val * leftListKernel volume i k₀ L (a * dt y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * w (g * jA A τ y)) := fun w => by
    congr 1; funext x; ring
  have l2 : ∀ w : G k n → ℂ, GeneralLinearIntegral volume (fun y => MatrixFourierTransform₂ volume Ψ y.val * w (g * jA A τ y⁻¹) * rightListKernel volume i k₀ L (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)) =
      GeneralLinearIntegral volume (fun y => Ψ' y.val * rightListKernel volume i k₀ L (a / dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * w (g * jA A τ y⁻¹)) := fun w => by
    congr 1; funext x; rw [show MatrixFourierTransform₂ volume Ψ x.val = Ψ' x.val from (hΨ' _).symm]; ring
  have fin := integral_congr_ae (μ := ν) (ae_of_all _ fun x => ((l1 (F x)).symm.trans ((hF x).1.2 i k₀ hk₀ a Ψ g)).trans (l2 (F x)))
  exact (l1 fun g => ∫ x, F x g ∂ν).trans (s1.trans (fin.trans (s2.symm.trans (l2 fun g => ∫ x, F x g ∂ν).symm)))

end GeneralLinearForms.Proofs₂.DominatedFamilyIntegral
