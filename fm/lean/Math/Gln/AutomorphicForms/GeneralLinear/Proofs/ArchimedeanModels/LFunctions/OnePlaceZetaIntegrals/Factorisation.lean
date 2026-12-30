import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.OnePlaceZetaIntegrals.LeftRightIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.SchwartzIntegrability

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.DeepCharacters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

open GeneralLinearForms.Proofs₂.L_j35
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def hh (m : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) (X : ι → Mx n 𝕜) : ℂ :=
  (if h : ∀ i, IsUnit (of (X i)) then m fun i => (h i).unit else 0) * ∏ i, mp (of (X i)).det (s - ((n : ℂ) + 1) / 2)

theorem ZIi_eq_prod_mul_hh [MeasurableSpace 𝕜] (Ψ : ι → Mx n 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) (X : ι → Mx n 𝕜) : ZIi Ψ m s X = (∏ j, Ψ j (X j)) * hh m s X := by
  unfold ZIi hh; ring

theorem unit_I1 : IsUnit (of (I1 : Mx n 𝕜)) := by rw [of_I1]; exact isUnit_one

theorem auxiliaryFunction_one (m : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) : hh m s (fun _ => I1) = m 1 := by
  unfold hh
  rw [dif_pos fun _ => unit_I1]
  have e : ∀ z : ℂ, mp (of (I1 : Mx n 𝕜)).det z = 1 := by
    intro z; rw [of_I1, det_one]; simp [mp, md]
  simp only [e, Finset.prod_const_one, mul_one]
  congr 1
  funext j
  apply Units.ext
  exact of_I1

theorem hh_cont (m : (ι → GL (Fin n) 𝕜) → ℂ) (hm : Continuous m) (s : ℂ) : ContinuousAt (hh m s) fun _ => I1 := by
  unfold hh
  apply ContinuousAt.mul
  · have h1 : ContinuousAt (fun X : ι → Mx n 𝕜 => m fun j => uf (X j)) fun _ => I1 := by
      apply hm.continuousAt.comp
      apply continuousAt_pi.2
      intro j
      exact ContinuousAt.comp (f := fun X : ι → Mx n 𝕜 => X j) (g := uf) (continuousAt_toUnit I1 unit_I1) (continuous_apply j).continuousAt
    refine h1.congr ?_
    have h2 : ∀ᶠ X : ι → Mx n 𝕜 in 𝓝 fun _ => I1, ∀ j, IsUnit (of (X j)) := by
      rw [eventually_all]
      intro j
      exact (continuous_apply j).continuousAt.eventually (unit_open.mem_nhds unit_I1)
    filter_upwards [h2] with X hX
    rw [dif_pos hX]
    congr 1
    funext j
    unfold uf
    rw [dif_pos (hX j)]
  · apply tendsto_finsetProd
    intro j _
    unfold mp
    apply Complex.continuous_exp.continuousAt.comp
    apply ContinuousAt.mul continuousAt_const
    apply Complex.continuous_ofReal.continuousAt.comp
    have hd : Continuous fun X : ι → Mx n 𝕜 => md (of (X j)).det := by
      unfold md
      have : Continuous fun X : ι → Mx n 𝕜 => (of (X j) : Matrix (Fin n) (Fin n) 𝕜) := continuous_apply j
      exact (this.matrix_det.norm).pow _
    apply ContinuousAt.log hd.continuousAt
    rw [of_I1, det_one]; simp [md]

theorem fB_congr_of_eq_off_index (i : ι) (Ψ Ψ' : ι → Mx n 𝕜 → ℂ) (h : ∀ j, j ≠ i → Ψ j = Ψ' j) (κ : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) : fB i Ψ κ s = fB i Ψ' κ s := by
  funext X
  unfold fB fR
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem zetaIntegral_factorisation (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (i : ι) (Ψ : ι → Mx n 𝕜 → ℂ) (κ : (ι → GL (Fin n) 𝕜) → ℂ) (w : GL (Fin n) 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ)
    (hm : ∀ x, m x = κ x * w (x i)) (hκ : ∀ x x' : ι → GL (Fin n) 𝕜, (∀ j, j ≠ i → x j = x' j) → κ x = κ x') (s : ℂ) :
    ArchimedeanZetaIntegral₃ μ Ψ m s = (∫ Y, fa (Ψ i) w s Y ∂muM μ n n) * IntegralOffCoordinate (muM μ n n) i I1 (fB i Ψ κ s) := by
  have := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar (n := n) μ
  unfold ArchimedeanZetaIntegral₃
  simp_rw [fac i Ψ κ w m hm hκ s]
  exact split (muM μ n n) i I1 (fa (Ψ i) w s) (fB i Ψ κ s) (fB_eq_of_eq_off_index i Ψ κ s)

end GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
