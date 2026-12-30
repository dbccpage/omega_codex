import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.AbelianTwists.TwistByCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.AbelianParameterMultiplicities
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.FunctionalFamilySums (sph poly_sum fun_sum)

theorem near_n {F : Type} [Field F] [NumberField F] [(cofinite : Filter (RamanujanSelberg.Pl F)).NeBot] {φ ψ : Fam F}
    (h : ArtinGalois.Par.Near φ ψ) : φ.n = ψ.n := by
  obtain ⟨v, hv⟩ := Eventually.exists h
  exact eq_n hv

theorem mult_cast {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (hW : ArtinGalois.EL.WDa) (V : WD x n) (U : WD x m) (hU : Abel U)
    (he : ∀ μ, IsOpen {w | μ w = 1} → mult V μ = mult U μ) : V.tr = U.tr := by
  subst h
  exact tr_of_mult hW V U hU he

theorem unramifiedParameterMatch_of_inputs (hW : ArtinGalois.EL.WDa) (hs : ArtinGalois.AbelianExtensionCharacters.StepChars) (hM : Main) (hB : Base) (ho : Ops) (hG : FunGam) (h22 : ParameterEqOfGammaFactorEq) :
    UnramifiedParameterMatch := by
  intro a ε r hL K₀ k' _ _ _ σ A φ φ₀ θ η X o c hσ hi ho1 hae hc hic hη hA hX hN l hl
  obtain ⟨u, α, hu1, hus, hue, hα, -, hwi, hx⟩ := hs ℚ k' inferInstance
  obtain ⟨cu, θu, hcu, hiu, hθu⟩ := hx a ε r hL
  have hT : IsSum (⟨_, α, fun _ => 0⟩ : RamanujanSelberg.RealIsobaricSum ℚ) := ⟨fun _ => rfl, fun i => (hα i).1.2.1⟩
  have hnear : ArtinGalois.Pair.Near o u := hue.mp (hae.mono fun v h₁ h₂ m hm => (h₁ m hm).trans (h₂ m hm).symm)
  have hcu' : OfForm r u c := (hB.nearPar a ε r hL k' o c hc).1 u hus hnear
  have hiso : IsLocallyIsomorphicFamily θu θ := ((ho.1 a ε r hL ℚ k').2.2.2.1 cu θu θ hiu).1 (ind_of_fIso (fIso_of_ofForm₂ hL hM ho hcu' hcu) hic)
  have hθ := ((ho.1 a ε r hL ℚ ℚ).2.2.1 θu θ θu θu).2.2 hiso |>.2.2.2 _ hθu
  have hfη : Functional ε r η := fun_twist hL hM hB.tw ho hσ hi hT (fun i => (hα i).1.1) hθ hη
  have descentField2 := hG a ε r hL ℚ X η hN (fun_sum hL hM ho hA hX) hfη (poly_sum hL hM ho hA hX)
  have hdX := ((hM.comp a ε r hL ℚ A hA.2).2 X hX).2.2.1
  have hdσ := ((hM.comp a ε r hL K₀ (single σ) fun _ => sph hσ).2 φ
    (((ho.1 a ε r hL K₀ K₀).2.2.2.2.2 σ φ).2 hσ)).2.2.1
  have hdθ := ((hM.comp a ε r hL ℚ _ hT.2).2 θ hθ).2.2.1
  have hdη := ((ho.2.1 a ε r hL ℚ ℚ).2.2.1 φ₀ θ η hη).1 (((ho.2.1 a ε r hL ℚ K₀).1 φ φ₀ hi).2.1 hdσ) hdθ
  obtain ⟨ψ, hψ, hv, -⟩ := hθ
  refine mult_cast (near_n hN) hW _ _ (abelian_of_isTen (hη.1 l) (abel_unr _ hl) (abel_sum (hv l) fun i => abel_of_one ?_ _))
    ((h22 a ε r hL ℚ X η hN hdX hdη descentField2).1 l).2.1
  exact (hψ i).1.symm.trans (hα i).1.1

end ArtinGaloisProofs.AbelianParameterMultiplicities
