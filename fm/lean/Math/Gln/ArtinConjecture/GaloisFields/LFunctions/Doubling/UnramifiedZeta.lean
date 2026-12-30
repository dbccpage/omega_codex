import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.UnramifiedTestFunction
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.SphericalBoundStatements
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedTwistZeta
open LocalCorrespondence ArtinGalois.AutZ
variable {x : LF}

theorem measureData_ex (x : LF) : Nonempty (Ms x) := by
  obtain ⟨ψ, h₁, h₂⟩ := (LocalCorrespondence.local_langlands_aux_statement_holds x).1
  obtain ⟨D, -⟩ := (LocalCorrespondence.local_langlands_aux_statement_holds x).2 ψ h₁ h₂
  exact ⟨D⟩

theorem cont_unr (χ : x.Kˣ →* ℂˣ) (h : ∀ t : x.Kˣ, ‖(t : x.K)‖ = 1 → χ t = 1) : Continuous χ := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun t =>
    ⟨(fun s : x.Kˣ => (s : x.K)) ⁻¹' Metric.sphere 0 ‖(t : x.K)‖,
      (IsUltrametricDist.isOpen_sphere (0 : x.K) (norm_ne_zero_iff.2 t.ne_zero)).preimage Units.continuous_val,
      by simp, fun s hs => ?_⟩)
  have hs' : ‖(s : x.K)‖ = ‖(t : x.K)‖ := by simpa using hs
  have e : χ (s * t⁻¹) = 1 := h _ (by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hs', mul_inv_cancel₀ (norm_ne_zero_iff.2 t.ne_zero)])
  rwa [map_mul, map_inv, mul_inv_eq_one] at e

end ArtinGaloisProofs.UnramifiedTwistZeta

open LocalCorrespondence ArtinGalois.AutZ in
theorem ArtinGalois.TDbl.unramifiedZetaValueOfBounds_holds : ArtinGalois.TDbl.UnramifiedZetaValueOfBounds := by
  unfold ArtinGalois.TDbl.UnramifiedZetaValueOfBounds
  intro x n hGJ hCo hCv L σ τ ρ B μ χ χ' Φ a b hn hμ hvol hU hG hI hχ hunr hχ' hT hΦ ha hb
  obtain ⟨D⟩ := ArtinGaloisProofs.UnramifiedTwistZeta.measureData_ex x
  obtain ⟨θ, hθ, hS⟩ := hCo D σ τ B a b hn hU hG hI
  have hint := (hCv D σ τ B μ 1 χ ArtinGalois.TDbl.integralMatricesIndicator ArtinGalois.TDbl.integralMatricesIndicator a b θ ((n : ℝ) / 2) hn hμ hI (ArtinGaloisProofs.UnramifiedTwistZeta.cont_unr χ hunr) hθ hS
    ArtinGaloisProofs.UnramifiedTwistZeta.schwartz_unramifiedTestFunction ArtinGaloisProofs.UnramifiedTwistZeta.schwartz_unramifiedTestFunction hχ).1 (by linarith)
  obtain ⟨e, he⟩ := hT
  let c : x.G n →* ℂˣ := (χ'.comp GeneralLinearGroup.det)⁻¹
  have hval : ∀ g : x.G n, ((GeneralLinearGroup.det g : x.Kˣ) : x.K) = g.val.det := fun g => rfl
  have hc1 : ∀ g : x.G n, ‖g.val.det‖ = 1 → χ' (GeneralLinearGroup.det g) = 1 := fun g hg => by
    refine Units.ext ?_
    rw [hχ', hunr _ (by rw [hval, hg]), hval, hg]
    simp
  have hc : ∀ g : x.G n, ‖g.val.det‖ = 1 → c g = 1 := fun g hg => by
    show (χ' (GeneralLinearGroup.det g))⁻¹ = 1
    rw [hc1 g hg, inv_one]
  let τ' := ArtinGaloisProofs.UnramifiedTwistZeta.twI τ c hc
  let B' : ρ.V →ₗ[ℂ] τ'.V →ₗ[ℂ] ℂ := B.comp e.symm.toLinearMap
  have hs : ∀ g u, e.symm (ρ.π g u) = (χ' (GeneralLinearGroup.det g) : ℂ) • σ.π g (e.symm u) := fun g u => by
    conv_lhs => rw [← e.apply_symm_apply u, he, map_smul, e.symm_apply_apply]
  have hB : ∀ g u v, B' (ρ.π g u) (τ'.π g v) = B' u v := fun g u v => by
    show B (e.symm (ρ.π g u)) ((((χ' (GeneralLinearGroup.det g))⁻¹ : ℂˣ) : ℂ) • τ.π g v) = B (e.symm u) v
    rw [hs, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    exact (Units.inv_mul_cancel_left _ _).trans (hI g (e.symm u) v)
  have hρ : ∀ k ∈ RamanujanSelberg.KO x.v n, ρ.π k (e a) = e a := fun k hk => by
    rw [he, hc1 k (ArtinGaloisProofs.UnramifiedTwistZeta.norm_det_of_mem_maximalCompact₆ hk), ha k hk]; simp
  have hτ : ∀ k ∈ RamanujanSelberg.KO x.v n, τ'.π k b = b := fun k hk => by
    show (c k : ℂ) • τ.π k b = b
    rw [hc k (ArtinGaloisProofs.UnramifiedTwistZeta.norm_det_of_mem_maximalCompact₆ hk), hb k hk]; simp
  obtain ⟨r, hr⟩ := hGJ L x n ρ τ' B' μ Φ (e a) b hμ hvol hB hΦ hρ hτ
  have hab : B' (e a) b = B a b := by
    show B (e.symm (e a)) b = B a b
    rw [e.symm_apply_apply]
  have hco : ∀ g, B' (ρ.π g (e a)) b = (χ' (GeneralLinearGroup.det g) : ℂ) * B (σ.π g a) b := fun g => by
    show B (e.symm (ρ.π g (e a))) b = _
    rw [hs, e.symm_apply_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ArtinGaloisProofs.UnramifiedTwistZeta.at_zero (μ := μ) (u := fun g : x.G n => ‖g.val.det‖)
    ArtinGaloisProofs.UnramifiedTwistZeta.measurable_norm_det (fun g => norm_pos_iff.2 (ArtinGaloisProofs.UnramifiedTwistZeta.det_ne g)) (fun g hg => ?_) hint
    (ArtinGaloisProofs.e_loc3.inverseLFactorZerosCountable_holds x n (L.r x n ρ) Φ hΦ).1 (B a b) r (fun s hs' => ?_)
  · by_contra hgt
    refine hg ?_
    have h0 : ArtinGalois.TDbl.integralMatricesIndicator (x := x) g.val = 0 := if_neg fun hl => hgt (ArtinGaloisProofs.UnramifiedTwistZeta.det_le g.val hl)
    simp [h0]
  · rw [← hab, ← hr s hs']
    congr 1
    unfold godementJacquetZeta₂
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have hu : ((‖g.val.det‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ArtinGaloisProofs.UnramifiedTwistZeta.det_ne g))
    beta_reduce
    rw [hco, hχ', hval]
    have hk : ((‖g.val.det‖ : ℝ) : ℂ) ^ s = ((‖g.val.det‖ : ℝ) : ℂ) ^ (-((n : ℂ) - 1) / 2) *
        ((‖g.val.det‖ : ℝ) : ℂ) ^ (s + ((n : ℂ) - 1) / 2) := by
      rw [← Complex.cpow_add _ _ hu]; congr 1; ring
    rw [hk]
    simp only [ArtinGalois.TDbl.integralMatricesIndicator]
    split_ifs <;> ring
