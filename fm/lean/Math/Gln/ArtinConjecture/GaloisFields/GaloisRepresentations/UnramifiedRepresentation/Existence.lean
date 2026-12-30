import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.Part02
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedRepresentation.Characters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedRepresentation.MatrixFamily
set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

namespace ArtinGaloisProofs.UnramifiedRepresentationExistence

theorem cont_choose {p : ℕ} [Fact p.Prime] (j : ℕ) : Continuous fun s : PadicHodge.Qp p => Ring.choose s j := by
  have : (fun s : PadicHodge.Qp p => Ring.choose s j) =
      fun s => ((j.factorial : PadicHodge.Qp p))⁻¹ * Polynomial.aeval s (descPochhammer ℤ j) := by
    funext s; rw [Ring.choose_eq_smul, Polynomial.aeval_eq_smeval, smul_eq_mul]
  rw [this]; exact continuous_const.mul ((descPochhammer ℤ j).continuous_aeval (A := PadicHodge.Qp p))

end ArtinGaloisProofs.UnramifiedRepresentationExistence

theorem ArtinGalois.AutomorphyLiftingGlobalData.unrRepEx_holds : ArtinGalois.AutomorphyLiftingGlobalData.UnrRepEx := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.UnrRepEx
  intro p _ m f H γ A hH hf hγ hd hA
  classical
  have f0 : 0 < f := hf.1.1
  have d1 : PadicHodge.Deg (1 : PadicHodge.Γ p) 0 0 := fun x _ => by simp
  obtain ⟨z, zm, zc, zi, zγ⟩ := ArtinGaloisProofs.UnramifiedRepresentationExistence.exists_continuous_additive_degree f0 hd
  choose F Fm Fc Fi Fγ using ArtinGaloisProofs.UnramifiedRepresentationExistence.exists_unramified_character_apply_eq hH hf hγ hd
  have h0 : ∀ c, A.val.charpoly.IsRoot c → c ≠ 0 := fun c hc h => by
    have := hA c hc
    rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨S, Ψ, hS, hmul, hone, hA', M, B, hB⟩ := ArtinGaloisProofs.UnramifiedRepresentationExistence.alg_ex A.val h0
  have key : ∀ a ∈ H, ∀ b ∈ H, a * b = 1 →
      Ψ (fun c => F c a) (z a) * Ψ (fun c => F c b) (z b) = 1 := by
    intro a ha b hb hab
    rw [hmul, ← zm, hab, zi 1 d1]
    exact hone _ fun c _ => by rw [← Fm c a ha b hb, hab, Fi c 1 H.one_mem d1]
  let ρ : LocalGaloisMatrixFunction p m := fun g => if hg : g ∈ H then
    ⟨Ψ (fun c => F c g) (z g), Ψ (fun c => F c g⁻¹) (z g⁻¹), key g hg g⁻¹ (H.inv_mem hg) (mul_inv_cancel g),
      key g⁻¹ (H.inv_mem hg) g hg (inv_mul_cancel g)⟩ else 1
  have hρ : ∀ g ∈ H, (ρ g).val = Ψ (fun c => F c g) (z g) := fun g hg => by
    simp only [ρ, dif_pos hg]
  refine ⟨ρ, ⟨hH, fun a ha b hb => ?_, ?_⟩, fun g hg hg0 => ?_, ?_⟩
  · refine Units.ext ?_
    rw [Units.val_mul, hρ _ (H.mul_mem ha hb), hρ a ha, hρ b hb, hmul, zm]
    congr 1
    funext c
    exact Fm c a ha b hb
  · have hG : ContinuousOn (fun g => ∑ c ∈ S, ∑ j ∈ Finset.range M,
        (F c g * Ring.choose (z g) j) • B c j) H :=
      continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun j _ =>
        ((Fc c).mul ((ArtinGaloisProofs.UnramifiedRepresentationExistence.cont_choose j).comp zc).continuousOn).smul continuousOn_const
    refine hG.congr fun g hg => ?_
    simp only
    rw [hρ g hg, hB]
  · refine Units.ext ?_
    rw [hρ g hg, zi g hg0, Units.val_one]
    exact hone _ fun c _ => Fi c g hg hg0
  · refine Units.ext ?_
    rw [hρ γ hγ, zγ]
    exact hA' _ fun c hc => Fγ c (hA c (hS c hc))
