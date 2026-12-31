import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InductiveStep.LowerRankIntegrand
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Part02

open Filter Complex Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.LastRowIntegrationFormula

variable {𝕜 : Type} [RCLike 𝕜] {m n r : ℕ}

theorem eta_contOn : ContinuousOn (eta : (Fin (m + 1) → 𝕜) → GL (Fin (m + 1)) 𝕜) {y | y (Fin.last m) ≠ 0} := by
  have hc : Continuous (lastRowMatrix₃ : (Fin (m + 1) → 𝕜) → Mx (m + 1) 𝕜) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    unfold lastRowMatrix₃
    by_cases h : a = Fin.last m
    · simp only [h, if_true]; exact continuous_apply b
    · simp only [h, if_false]; exact continuous_const
  exact (GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation.continuousOn_uu (𝕜 := 𝕜) (n := m + 1)).comp hc.continuousOn fun y hy =>
    (Matrix.isUnit_iff_isUnit_det _).2 (by show IsUnit (of (lastRowMatrix₃ y)).det; rw [det_eta]; exact (show y (Fin.last m) ≠ 0 from hy).isUnit)

theorem continuous_bn : Continuous (bn : GL (Fin n) 𝕜 → ℝ) := by
  unfold bn
  exact continuous_const.add (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (GeneralLinearForms.Proofs₂.ParameterTestIntegral.cont_val a b).norm.add (GeneralLinearForms.Proofs₂.ParameterTestIntegral.cont_inv a b).norm)

theorem entryBound_bn_self (g : GL (Fin n) 𝕜) : HasEntriesBoundedBy (bn g) g := by
  intro a b
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)
  have h2 : ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a)
  unfold bn
  constructor <;> linarith [norm_nonneg (g.val a b), norm_nonneg (g.inv a b)]

theorem Bn_of_le {C C' : ℝ} (h : C ≤ C') {g : GL (Fin n) 𝕜} (hg : HasEntriesBoundedBy C g) : HasEntriesBoundedBy C' g := fun a b => ⟨(hg a b).1.trans h, (hg a b).2.trans h⟩

theorem bounds (h : m + 1 ≤ n) (U : Set (GL (Fin (m + 1)) 𝕜)) (S : Set (Fin m → 𝕜)) (cf : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → ℂ)
    (mu : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → GL (Fin m) 𝕜) (Φ : (Fin (m + 1) → 𝕜) → ℂ) (hS : IsCompact S)
    (hcf : ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => cf p.1 p.2) (Set.univ ×ˢ U))
    (hmu : ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => mu p.1 p.2) (S ×ˢ U))
    (hΦ : HasCompactSupport Φ) (hsup : ∀ y ∈ tsupport Φ, y (Fin.last m) ≠ 0 ∧ eta y ∈ U) :
    ∃ B R Cc : ℝ, 1 ≤ B ∧ ∀ y ∈ tsupport Φ, ∀ x ∈ S, HasEntriesBoundedBy B (col m x * up h (eta y)) ∧ HasEntriesBoundedBy R (mu x (eta y)) ∧ ‖cf x (eta y)‖ ≤ Cc := by
  have hK : IsCompact (S ×ˢ tsupport Φ) := hS.prod hΦ.isCompact
  have he : ContinuousOn (fun p : (Fin m → 𝕜) × (Fin (m + 1) → 𝕜) => eta p.2) (S ×ˢ tsupport Φ) :=
    eta_contOn.comp continuous_snd.continuousOn fun p hp => (hsup p.2 hp.2).1
  have hp : ContinuousOn (fun p : (Fin m → 𝕜) × (Fin (m + 1) → 𝕜) => (p.1, eta p.2)) (S ×ˢ tsupport Φ) :=
    continuous_fst.continuousOn.prodMk he
  have c1 : ContinuousOn (fun p : (Fin m → 𝕜) × (Fin (m + 1) → 𝕜) => bn (col m p.1 * up h (eta p.2))) (S ×ˢ tsupport Φ) :=
    continuous_bn.comp_continuousOn (((GeneralLinearForms.Proofs₂.MirabolicExpansionPart1.cont_col (A := 𝕜) (n := n) (l := m)).comp continuous_fst).continuousOn.mul
      ((GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.cont_up 𝕜 h).comp_continuousOn he))
  have c2 : ContinuousOn (fun p : (Fin m → 𝕜) × (Fin (m + 1) → 𝕜) => bn (mu p.1 (eta p.2))) (S ×ˢ tsupport Φ) :=
    continuous_bn.comp_continuousOn (hmu.comp hp fun p hp' => ⟨hp'.1, (hsup p.2 hp'.2).2⟩)
  have c3 : ContinuousOn (fun p : (Fin m → 𝕜) × (Fin (m + 1) → 𝕜) => cf p.1 (eta p.2)) (S ×ˢ tsupport Φ) :=
    hcf.comp hp fun p hp' => ⟨Set.mem_univ _, (hsup p.2 hp'.2).2⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn c1
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn c2
  obtain ⟨Cc, hCc⟩ := hK.exists_bound_of_continuousOn c3
  refine ⟨max B 1, R, Cc, le_max_right _ _, fun y hy x hx => ⟨?_, ?_, hCc (x, y) ⟨hx, hy⟩⟩⟩
  · exact Bn_of_le (((le_abs_self _).trans (hB (x, y) ⟨hx, hy⟩)).trans (le_max_left _ _)) (entryBound_bn_self _)
  · exact Bn_of_le ((le_abs_self _).trans (hR (x, y) ⟨hx, hy⟩)) (entryBound_bn_self _)

theorem integrable_mul_modulusPow_last [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Φ : (Fin (m + 1) → 𝕜) → ℂ) (hc : Continuous Φ)
    (hΦ : HasCompactSupport Φ) (hsup : ∀ y ∈ tsupport Φ, y (Fin.last m) ≠ 0) (e : ℂ) :
    Integrable (fun y => Φ y * mp (y (Fin.last m)) e) (Measure.pi fun _ : Fin (m + 1) => μ) := by
  have h1 : ContinuousOn (fun y : Fin (m + 1) → 𝕜 => Φ y * mp (y (Fin.last m)) e) (tsupport Φ) := by
    refine hc.continuousOn.mul ?_
    unfold mp
    refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_))
    exact ContinuousOn.log ((GeneralLinearForms.Proofs₂.ParameterTestIntegral.modulus_continuous₂.comp (continuous_apply _)).continuousOn) fun y hy => (md_pos (hsup y hy)).ne'
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 (h1.integrableOn_compact hΦ.isCompact)
  intro y hy
  exact subset_tsupport _ (fun h0 => hy (by simp [h0]))

end GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
