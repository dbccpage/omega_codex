import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.SupercuspidalAverage
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.PeriodFunctional
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open NumberField IsDedekindDomain ArtinGalois.EllipticWhittakerLocal

section loc
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G) {m : ℕ}

theorem ev_val (W : Q.x.G (m + 1) → ℂ) (g : Q.x.G (m + 1)) : LocalCorrespondence.ev W g.val = W g := by
  unfold LocalCorrespondence.ev
  rw [dif_pos ((Matrix.isUnit_iff_isUnit_det g.val).1 (Units.isUnit g)).ne_zero]
  congr 1
  exact Units.ext rfl

theorem whittaker_rightTranslate_mem_succ {σ : LocalCorrespondence.Irr Q.x (m + 1)} {ψ : AddChar Q.x.K Circle} {W : Q.x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh ψ)
    (y : Q.x.G (m + 1)) : (fun c => W (c * y)) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  exact ⟨Λ, σ.π y a, hΛ, funext fun c => by
    show Λ (σ.π (c * y) a) = Λ (σ.π c (σ.π y a))
    rw [map_mul, Module.End.mul_apply]⟩

theorem splitPlace_unipotent_average_eq_zero (hSC : SupercuspidalWhittakerMirabolicSupport) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} (h1 : σ₁.SC) (hD : Q.Dist σ₁ σ₂)
    {W₁ W₂ : Q.x.G (m + 1) → ℂ} (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹) {i : ℕ} (hi : 0 < i)
    (hi' : i < m + 1) (h : Q.x.G (m + 1)) : ∃ s : Finset (RamanujanSelberg.Blk (m + 1) i → Q.x.K), s.Nonempty ∧
      ∀ s' : Q.x.G (m + 1), ∑ x ∈ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ ((RamanujanSelberg.uni x * h)⁻¹ * s').val = 0 := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW₁
  have hΛ' : ∀ b, (fun c => Λ (σ₁.π c b)) ∈ σ₁.Wh Q.D.ψ := fun b => ⟨Λ, b, hΛ, rfl⟩
  obtain ⟨s, hs, hsum⟩ := sc_avg σ₁ h1 hi hi' (σ₁.π h a)
  refine ⟨s, hs, fun s' => ?_⟩
  obtain ⟨ℓ, hℓ⟩ := ArtinGaloisProofs.SplitInversionFormula.perLin Q hSC h1 Λ hΛ' (whittaker_rightTranslate_mem_succ Q hW₂ s')
  have key : ∀ Y : Q.x.G (m + 1), Q.SplitTestFunctionOfWhittaker (fun c => Λ (σ₁.π c a)) W₂ (Y⁻¹ * s').val = ℓ (σ₁.π Y a) := by
    intro Y
    obtain ⟨hY, hhY⟩ := ArtinGaloisProofs.SplitInversionFormula.up_surj Q Y
    calc Q.SplitTestFunctionOfWhittaker (fun c => Λ (σ₁.π c a)) W₂ (Y⁻¹ * s').val
        = Q.per (fun c => Λ (σ₁.π c a)) (fun c => W₂ (c * (Y⁻¹ * s'))) := by
          unfold QS.SplitTestFunctionOfWhittaker
          congr 1
          funext c
          rw [← Units.val_mul, ev_val]
      _ = Q.per (fun c => (fun c => Λ (σ₁.π c a)) (c * Q.up hY))
            (fun c => (fun c => W₂ (c * (Y⁻¹ * s'))) (c * Q.up hY)) :=
          (hD _ (hΛ' a) _ (whittaker_rightTranslate_mem_succ Q hW₂ (Y⁻¹ * s')) hY).symm
      _ = Q.per (fun c => Λ (σ₁.π c (σ₁.π Y a))) (fun c => W₂ (c * s')) := by
          rw [hhY]
          congr 1
          · funext c
            show Λ (σ₁.π (c * Y) a) = _
            rw [map_mul, Module.End.mul_apply]
          · funext c
            show W₂ (c * Y * (Y⁻¹ * s')) = _
            rw [mul_assoc, mul_inv_cancel_left]
      _ = ℓ (σ₁.π Y a) := (hℓ _).symm
  simp only [key, map_mul, Module.End.mul_apply]
  rw [← map_sum, hsum, map_zero]
end loc

end ArtinGaloisProofs.ThetaSpectralExpansion
