import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.TateConductor
import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.DualLattices
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.FourierTransformBallAtOne
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5e_sharp

theorem hat_ball {y : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms y) (hψ : PsiUnr D.ψ) (ϖ : y.Kˣ) (f : ℕ) (b : Fin 1 → y.K) :
    LocalCorrespondence.hat D (ballOne ϖ f) b =
      if ‖b 0‖ ≤ ‖(ϖ : y.K) ^ f‖⁻¹ then vol D ‖(ϖ : y.K) ^ f‖ * (D.ψ (b 0) : ℂ) else 0 := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have hr : (ϖ : y.K) ^ f ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have e : ∀ v : Fin 1 → y.K, ballOne ϖ f ((fun _ => 1) + v) * (D.ψ (((fun _ => 1) + v) ⬝ᵥ b) : ℂ) =
      (D.ψ (b 0) : ℂ) * ((RankOneClosedBall y ‖(ϖ : y.K) ^ f‖).indicator (fun _ => (1 : ℂ)) v *
        (D.ψ (-(∑ i, v i * (-b) i)) : ℂ)) := fun v => by
    have e1 : ArtinGalois.EllipticPrimeRank.Congr y ϖ f (((fun _ => 1) + v : Fin 1 → y.K) 0) ↔ v ∈ RankOneClosedBall y ‖(ϖ : y.K) ^ f‖ := by
      rw [mem_rankOneClosedBall (norm_nonneg _)]
      simp [ArtinGalois.EllipticPrimeRank.Congr]
    have e2 : ((fun _ => 1) + v : Fin 1 → y.K) ⬝ᵥ b = b 0 + -(∑ i, v i * (-b) i) := by
      simp [dotProduct, add_mul]
    simp only [ballOne, Set.indicator_apply, e1, e2, AddChar.map_add_eq_mul, Circle.coe_mul]
    split_ifs <;> ring
  show ∫ a, ballOne ϖ f a * (D.ψ (a ⬝ᵥ b) : ℂ) ∂mu D (Fin 1) = _
  rw [← integral_add_left_eq_self (μ := mu D (Fin 1)) _ (fun _ => (1 : y.K))]
  simp only [e]
  rw [integral_const_mul, int_psi D hψ hr (-b), Set.indicator_apply, mem_rankOneClosedBall (inv_nonneg.2 (norm_nonneg _)),
    Pi.neg_apply, norm_neg]
  split_ifs <;> ring

end ArtinGaloisProofs.FourierTransformBallAtOne

theorem ArtinGalois.EllipticWhittakerLocal.e6HatBall_holds : ArtinGalois.EllipticWhittakerLocal.E6HatBall := by
  unfold ArtinGalois.EllipticWhittakerLocal.E6HatBall ArtinGalois.EllipticWhittakerLocal.HatBallSt
  intro y D ϖ f _ hψ
  exact ⟨ArtinGaloisProofs.a5e_sharp.vol D ‖(ϖ : y.K) ^ f‖,
    ArtinGaloisProofs.a5e_sharp.vol_ne D (norm_pos_iff.2 (pow_ne_zero _ ϖ.ne_zero)),
    fun b => ArtinGaloisProofs.FourierTransformBallAtOne.hat_ball D hψ ϖ f b⟩
