import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CompletedLFunction.ExponentialType
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.WhittakerTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseCompletedLFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.LongWeylElement

theorem conj_additiveChar (x : ℝ) : conj (ek x) = ek (-x) := by
  simp only [ek, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast, map_neg, Complex.ofReal_neg]
  congr 1
  have : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
  rw [this]; ring

theorem continuous_transposeInverse₂ {m : ℕ} : Continuous (transposeInverse₃ : GL (Fin m) ℝ → GL (Fin m) ℝ) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun g : GL (Fin m) ℝ => (g⁻¹.val)ᵀ
    exact (Units.continuous_val.comp continuous_inv).matrix_transpose
  · show Continuous fun g : GL (Fin m) ℝ => (g.val)ᵀ
    exact Units.continuous_val.matrix_transpose

theorem continuous_dl_and_conj_dl_uni_mul {m : ℕ} {W : GL (Fin m) ℝ → ℂ} (h : IsWhittakerTypeWithGauges (-1) W) : Continuous (dl W) ∧
    ∀ u x, Uni u → conj (dl W (u * x)) = ek ((-1 : ℝ) * sup 0 u) * conj (dl W x) := by
  have hm : ReductionTheory.MatApi ℝ m := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main ℝ m
  refine ⟨h.1.comp (continuous_const.mul continuous_transposeInverse₂), fun u x hu => ?_⟩
  have e : wl m * transposeInverse₃ (u * x) = (wl m * transposeInverse₃ u * wl m) * (wl m * transposeInverse₃ x) := by
    rw [GeneralLinearForms.Proofs₂.LongWeylElement.invTranspose_mul₁₁]
    calc wl m * (transposeInverse₃ u * transposeInverse₃ x) = wl m * transposeInverse₃ u * 1 * transposeInverse₃ x := by group
      _ = _ := by rw [← longWeylElement_mul_self (R := ℝ) (n := m)]; group
  show conj (W (wl m * transposeInverse₃ (u * x))) = _ * conj (W (wl m * transposeInverse₃ x))
  rw [e, h.2.1 _ _ (uni_conj hm u hu), sup_conj, sup_inv hm u hu, map_mul, conj_additiveChar]
  congr 2
  ring

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k]

theorem vb (hwf : St_wf) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) {m : ℕ} (h0 : 0 < m) φ hφ (S : Finset (Pl k)) M (b : Sys k) (κ' : G k m → ℂ) (L : (k →+* ℂ) → List CharacterEntry)
    (𝒰 : Submodule ℂ (AdelicBoundedContinuous k m)) (hcs : IsClosedInvariantFormSpace ⟨m, h0, φ, hφ⟩ M 𝒰) (hsat : ∀ v ∈ 𝒰, ∀ u ∉ S, Sat u v (b u)) (hK : MdK A L 𝒰 κ')
    (F : (k →+* ℂ) → GL (Fin m) ℝ → ℂ) (hF : ∀ τ, F τ ∈ NormalisedPrincipalSeries (L τ)) (x₀ : GL (Fin m) (EE k)) (hx : ∀ τ, Wf volume (-1) (L τ) (F τ) (A.gI τ x₀) ≠ 0) :
    ∃ v : G k m → ℂ, IsFormWithFactoredWhittaker A ⟨m, h0, φ, hφ⟩ S M b κ' v (fun τ => Wf volume (-1) (L τ) (F τ)) := by
  obtain ⟨v, hv, _, _, hMv⟩ := hK F hF
  obtain ⟨y0, hy0, hκ⟩ := hMv.2.1
  have v0 : v ≠ 0 := by
    rintro rfl
    have := hMv.2.2 y0 x₀ hy0
    have z : co (((-1 : ℤ) : ℤ) : k) 0 ((0 : AdelicBoundedContinuous k m) : G k m → ℂ) = 0 := GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart.fourierCoeff_zero _ _
    rw [z] at this
    exact mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun τ _ => hx τ) this.symm
  exact ⟨v, ((hcs.2 v hv).1).resolve_left v0, (hcs.2 v hv).2.1, hsat v hv, hMv.2,
    fun τ => (hwf ℝ volume m (-1) GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart.sd_vol (by norm_num) (L τ)).1 (F τ) (hF τ)⟩

theorem realComponent_longWeyl (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (τ : k →+* ℂ) : A.gI τ (wl m : GL (Fin m) (EE k)) = wl m := map_longElement _

end GeneralLinearForms.Proofs₂.ConverseCompletedLFunction
