import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.CoefficientActions
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.thm4
noncomputable section
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 800000 in
theorem reduce (hS : ArtinGalois.AnnulusStrictnessInputs.Strict p) (hM : ArtinGalois.AnnulusStrictnessInputs.ContMult p) (hCi : ArtinGalois.AnnulusStrictnessInputs.CircleM p) : AnnulusCohomologyBound p := by
  intro hp7 hCirc hOpen hAS H G' hHo hN hG'o hle
  obtain ⟨G'', a, c, hG''le, hG''N, hmain⟩ := hCi hp7 hCirc hOpen hAS H G' hHo hN hG'o hle
  refine ⟨max c 1, ?_⟩
  intro R _ _ _ htor hdvd d ρ th hρ1 hρmul hρc hG' hth
  have hdvdc : PolynomialVariableImage p R ^ c ∣ (p : R) := (pow_dvd_pow _ (le_max_left c 1)).trans hdvd
  have hdvd1 : PolynomialVariableImage p R ∣ (p : R) := (dvd_pow_self _ (by omega : max c 1 ≠ 0)).trans hdvd
  have hG'c : ∀ g ∈ G', ∀ i j, ρ g i j - (1 : Matrix (Fin d) (Fin d) R) i j ∈ Ideal.span {PolynomialVariableImage p R} ^ c :=
    fun g hg i j => Ideal.pow_le_pow_right (le_max_left c 1) (hG' g hg i j)
  obtain ⟨H0, H1⟩ := hmain R htor hdvdc d ρ th hρ1 hρmul hρc hG'c hth
  obtain ⟨hmul, hfix, hcont, hthf⟩ := hM hp7 R htor hdvd1
  obtain ⟨hthm, hthc⟩ := hthf th hth
  have hSt := hS hp7 hAS R htor hdvd1
  have hinj : Function.Injective (toTensorAnnulus p R (d := d)) := toTensorAnnulus_inj hSt
  have hle'' : G'' ≤ H := hG''le.trans hle
  refine ⟨a, ?_, ?_⟩
  · intro y _ hcob
    obtain ⟨w, hw⟩ := hcob
    obtain ⟨v, hv⟩ := ker_abs H G'' hle'' (coefficientInclusionAddHom (d := d)) hinj (twistedMatrixAction p R ρ th) (tensorAnnulusAction p R ρ th)
      (fun g u => (tensorAnnulusAction_toTensorAnnulus hfix ρ th g u).symm) (fun w hw' => H0 w hw') y w (fun g hg => hw g hg)
    refine ⟨PolynomialVariableImage p R ^ a • v, fun g hg => ?_⟩
    have e : twistedMatrixAction p R ρ th g (PolynomialVariableImage p R ^ a • v) = PolynomialVariableImage p R ^ a • twistedMatrixAction p R ρ th g v := by
      simp only [twistedMatrixAction]; rw [Matrix.mulVec_smul, smul_comm]
    rw [Pi.smul_apply, hv g hg, smul_sub, e]
  · intro y' hy'
    obtain ⟨w, hw⟩ := H1 y' hy'
    set z : Γ p → Fin d → AnnulusBaseChange p R := fun g => AnnulusBaseChangeX p R ^ a • y' g - (ρV ρ th g w - w) with hzdef
    have hzc : ∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g + ρV ρ th g (z h) := by
      intro g hg h hh
      simp only [hzdef]
      rw [hy'.2 g hg h hh, ρV_apply, tensorAnnulusAction_mul hfix hmul ρ th g h (hρmul g hg h hh) (hthm g h), map_sub, map_sub,
        ρV_apply, ρV_apply, ρV_apply, ρV_apply, tensorAnnulusAction_smulX hfix, smul_add]
      abel
    have hstab : ∀ g u, ρV ρ th g (coefficientInclusionAddHom u) ∈ Set.range (coefficientInclusionAddHom (d := d)) :=
      fun g u => ⟨twistedMatrixAction p R ρ th g u, (tensorAnnulusAction_toTensorAnnulus hfix ρ th g u).symm⟩
    have hzH := infl_abs H G'' hle'' hG''N coefficientInclusionAddHom (ρV ρ th) hstab (fun w hw' => H0 w hw') z hzc
      (fun g hg => hw g hg)
    let y : Γ p → Fin d → R := fun g => Classical.epsilon fun u => coefficientInclusionAddHom u = z g
    have hy : ∀ g ∈ H, toTensorAnnulus p R (y g) = z g := fun g hg => Classical.epsilon_spec (hzH g hg)
    refine ⟨y, w, ⟨?_, ?_⟩, ?_⟩
    · intro k g₀ hg₀
      have h1 := hy'.1 k g₀ hg₀
      have h2 := tensorAnnulusAction_cont hcont H ρ th hρc hthc w k g₀ hg₀
      have h3 : ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, g ∈ H := self_mem_nhdsWithin
      filter_upwards [h1, h2, h3] with g hg1 hg2 hg3
      show y g - y g₀ ∈ _
      apply toTensorAnnulus_strict hSt
      have e : toTensorAnnulus p R (y g - y g₀) = AnnulusBaseChangeX p R ^ a • (y' g - y' g₀) -
          (tensorAnnulusAction p R ρ th g w - tensorAnnulusAction p R ρ th g₀ w) := by
        rw [← jT_eq_toTensorAnnulus, map_sub, jT_eq_toTensorAnnulus, jT_eq_toTensorAnnulus, hy g hg3, hy g₀ hg₀]
        simp only [hzdef, ρV_apply]
        rw [smul_sub]; abel
      rw [e]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hg1) hg2
    · intro g hg h hh
      apply hinj
      rw [hy _ (H.mul_mem hg hh), hzc g hg h hh, ← jT_eq_toTensorAnnulus, map_add, jT_eq_toTensorAnnulus, jT_eq_toTensorAnnulus, ← tensorAnnulusAction_toTensorAnnulus hfix,
        hy g hg, hy h hh, ρV_apply]
    · intro g hg
      rw [hy g hg]
      simp only [hzdef, ρV_apply]
      abel

end
end ArtinGaloisProofs.thm4
