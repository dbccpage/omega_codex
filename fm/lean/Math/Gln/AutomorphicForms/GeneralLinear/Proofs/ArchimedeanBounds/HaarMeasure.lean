import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.CapelliProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.DixmierMalliavin.SmoothCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.IntegrationOnMatrices

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanHaarMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.ArchimedeanBounds_res

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

theorem emb : Topology.IsOpenEmbedding (vl : GL (Fin n) 𝕜 → Mx n 𝕜) := GodementJacquet.MatrixIwasawaIntegration.emb

theorem smooth_comp_inv₂ {f : GL (Fin n) 𝕜 → ℂ} (h : Sm f) : Sm fun x => f x⁻¹ := by
  have e : ∀ g : GL (Fin n) 𝕜, (fun a b => (Matrix.of (vl g))⁻¹ a b) = vl g⁻¹ := fun g => (Matrix.coe_units_inv g).symm
  refine smooth_of_contDiffOn (Ψ := fun x => ex0 f fun a b => (Matrix.of x)⁻¹ a b) (fun g => by simp only [e, extendZero_apply_toMatrix]) ?_
  refine ((smooth_iff_contDiffOn_extendZero f).1 h).comp (contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => DixmierMalliavinGeneralLinear.contDiffOn_matrix_inv_entry₂ a b) fun x hx => ?_
  obtain ⟨g, rfl⟩ := exists_toMatrix_eq_of_mem hx
  simp only [e]; exact mem_U _

theorem smooth_mul₂ {F G : GL (Fin n) 𝕜 → ℂ} (hF : Sm F) (hG : Sm G) : Sm (fun g => F g * G g) := by
  rw [smooth_iff_contDiffOn_extendZero, extendZero_mul₄]; exact ((smooth_iff_contDiffOn_extendZero F).1 hF).mul ((smooth_iff_contDiffOn_extendZero G).1 hG)

theorem borel₂ : BorelSpace (GL (Fin n) 𝕜) := ⟨rfl⟩

theorem main : ArchimedeanWhittakerIntegrals.St_hg → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist := by
  intro hg 𝕜 _ n
  have := borel₂ (𝕜 := 𝕜) (n := n)
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  refine ⟨?_, fun ν hν W hW => ?_⟩
  · borelize 𝕜
    obtain ⟨ν, h1, h2, h3, -⟩ := hg 𝕜 Measure.addHaar inferInstance n
    exact ⟨ν, h1, h2, h3⟩
  have := hν.1
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (emb.image_mem_nhds.2 hW)
  let f : ContDiffBump (vl (1 : GL (Fin n) 𝕜)) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let K : Set (GL (Fin n) 𝕜) := vl ⁻¹' Metric.closedBall (vl 1) ε
  have hK : IsCompact K := emb.isInducing.isCompact_preimage' (isCompact_closedBall _ _) (hball.trans (image_subset_range _ _))
  have hKW : K ⊆ W := fun x hx => by
    obtain ⟨y, hy, e⟩ := hball hx
    rwa [← emb.injective e]
  let β : GL (Fin n) 𝕜 → ℝ := fun x => f (vl x) * f (vl x⁻¹)
  have hc : Continuous β := (f.continuous.comp emb.continuous).mul ((f.continuous.comp emb.continuous).comp continuous_inv)
  have h0 : ∀ x ∉ K, β x = 0 := fun x hx => by
    have : f (vl x) = 0 := image_eq_zero_of_notMem_tsupport (by rw [f.tsupport_eq]; exact hx)
    simp [β, this]
  have hn : ∀ x, 0 ≤ β x := fun x => mul_nonneg f.nonneg f.nonneg
  have hp : 0 < ∫ x, β x ∂ν := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.intro hK h0) hn (x := 1) (by
    have : f (vl 1) = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
    simp [β, this])
  have hs : Sm fun x : GL (Fin n) 𝕜 => ((f (vl x) : ℝ) : ℂ) :=
    smooth_of_contDiffOn (Ψ := fun x => ((f x : ℝ) : ℂ)) (fun _ => rfl) (Complex.ofRealCLM.contDiff.comp f.contDiff).contDiffOn
  have hs2 : Sm fun x => (((∫ x, β x ∂ν)⁻¹ * β x : ℝ) : ℂ) := by
    simpa [β] using smooth_mul₂ (CapelliDeterminantFormula.smoothGL_const (((∫ x, β x ∂ν)⁻¹ : ℝ) : ℂ)) (smooth_mul₂ hs (smooth_comp_inv₂ hs))
  refine ⟨fun x => (∫ x, β x ∂ν)⁻¹ * β x, ⟨⟨continuous_of_smoothGL hs2, HasCompactSupport.intro hK fun x hx => by simp [h0 x hx]⟩, hs2⟩,
    fun x => ⟨mul_nonneg (inv_nonneg.2 hp.le) (hn x), by simp [β, mul_comm]⟩, (closure_minimal (fun x hx => ?_) hK.isClosed).trans hKW, ?_⟩
  · by_contra h; exact hx (by simp [h0 x h])
  · rw [integral_const_mul, inv_mul_cancel₀ hp.ne']

end GeneralLinearForms.Proofs₂.ArchimedeanHaarMeasure
