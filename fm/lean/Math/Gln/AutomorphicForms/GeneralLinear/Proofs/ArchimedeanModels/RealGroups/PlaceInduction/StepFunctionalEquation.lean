import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.LocalFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ModerateGrowth

open Complex Matrix RamanujanSelberg MeasureTheory

namespace GeneralLinearForms.Proofs₂.PlaceStepFunctionalEquation
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground

theorem main : GeneralLinearForms.ArchimedeanModels.St_top → CoefficientsModerateGrowth → KernelOperatorStatement → St_fkG → St_int → FunctionalEquationOfCoefficients := by
  intro top lgW fk fkG int k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 τ i kL kR hμ hU hV hct hL hR hFE v hv
  have hRs := top k 𝕜 μ ι A f M 𝒰 𝒱 hU hV i
  have hLG := lgW 𝕜 f.n (AdelicBoundedContinuous k f.n) (RepresentationAtInfinitePlace A i) 𝒱 (DerivativeWordsBound A) τ 0 hRs hct v hv
  refine (fkG 𝕜 μ f.n _ (MonoidHom.id _) kL kR _ hμ hL hR hLG).2 fun a Ψ g => ?_
  obtain ⟨hKM, hiff⟩ := fk k 𝕜 μ ι A f.n i kL kR hμ hL hR
  have hctg : Ctv (DerivativeWordsBound A) 𝒱 (τ.comp (RepresentationAtInfinitePlace A i g : AdelicBoundedContinuous k f.n →ₗ[ℂ] AdelicBoundedContinuous k f.n)) := by
    obtain ⟨N, C, hC⟩ := hct
    obtain ⟨K, Mn, hK⟩ := hRs.ng N
    set Cg : ℝ := 1 + ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) with hCg
    have hs : ∀ a b, ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by
      intro a b
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ a))
      exact Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun j _ => by positivity) (Finset.mem_univ b)
    have hC1 : 1 ≤ Cg := by
      rw [hCg]
      have : 0 ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
      linarith
    have hbn : HasEntriesBoundedBy Cg g := fun a b => by
      have := hs a b
      have h0 := norm_nonneg (g.inv a b)
      have h1 := norm_nonneg (g.val a b)
      constructor <;> rw [hCg] <;> linarith
    refine ⟨N, C * (K * Cg ^ Mn), fun w hw B hB => ?_⟩
    have := hC _ (hRs.tr w hw g) _ (hK w hw B g Cg hC1 hbn hB)
    calc ‖(τ.comp (RepresentationAtInfinitePlace A i g : AdelicBoundedContinuous k f.n →ₗ[ℂ] AdelicBoundedContinuous k f.n)) w‖ = ‖τ (RepresentationAtInfinitePlace A i g w)‖ := rfl
      _ ≤ C * (K * Cg ^ Mn * B) := this
      _ = C * (K * Cg ^ Mn) * B := by ring
  obtain ⟨u, _, hu, _, hτ⟩ := int k 𝕜 μ ι A f M 𝒰 𝒱 _ hμ.1 hU hV hctg i _ (hKM a Ψ) v hv
  have hu0 : u = 0 := by
    ext y
    have h1 := (hiff v v.continuous ⟨‖v‖, fun y => v.norm_coe_le_norm y⟩).1 (hFE v hv) a Ψ y
    rw [← hu] at h1
    exact h1
  rw [hu0, map_zero] at hτ
  show GeneralLinearIntegral μ (fun x => FunctionalEquationKernelDifference μ kL kR a Ψ x * TwistedWhittakerCoefficient (RepresentationAtInfinitePlace A i) τ 0 v (g * x)) = 0
  refine Eq.trans ?_ hτ.symm
  congr 1
  funext x
  unfold TwistedWhittakerCoefficient
  have : mp (g * x).val.det (0 : ℂ) = 1 := by simp [mp]
  rw [this, mul_one, map_mul, ContinuousLinearMap.mul_apply]
  rfl

end GeneralLinearForms.Proofs₂.PlaceStepFunctionalEquation
