import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.ArchimedeanEquality
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.CharacterMultiplicities
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module Filter
open ArtinGalois.LocalGlobalCompatibilityInputs (TwBy CondLe DeligneHenniartStability)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e22

theorem loc_fin {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hP : ArtinGalois.DeligneLocalConstants.Loc) (hSt : DeligneHenniartStability) (hL : IsLocalLanglandsData a ε r) {x : LF} {n m : ℕ}
    (h : n = m) (V : WD x n) (W : WD x m) (hdet : ∀ w, (V.ρ w).det = (W.ρ w).det)
    (hloc : ∀ (D : Ms x) Φ, deg Φ = -1 → ∃ c : ℂ, c ≠ 0 ∧ ∀ (χ : x.Kˣ →* ℂˣ) (U U' : WD x n) (T T' : WD x m),
      Continuous χ → TwBy a V χ U → U.IsDual U' → TwBy a W χ T → T.IsDual T' →
      ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * T'.WeilDeligneLFactorInv Φ (1 - s) = c * (T.eps ε Φ D.ψ s * T.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s)))
    (D₀ : Ms x) :
    (∀ μ : x.W →* ℂˣ, IsOpen {w | μ w = 1} → ArtinGalois.Par.mult V μ = ArtinGalois.Par.mult W μ) ∧
    ∀ (D : Ms x) Φ (χ : x.Kˣ →* ℂˣ) (U U' : WD x n) (T T' : WD x m), Continuous χ → deg Φ = -1 →
      TwBy a V χ U → U.IsDual U' → TwBy a W χ T → T.IsDual T' →
      ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * T'.WeilDeligneLFactorInv Φ (1 - s) = T.eps ε Φ D.ψ s * T.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s) := by
  subst h
  have g : ∀ (D : Ms x) Φ, deg Φ = -1 → ∀ (χ : x.Kˣ →* ℂˣ) (U U' : WD x n) (T T' : WD x n), Continuous χ →
      TwBy a V χ U → U.IsDual U' → TwBy a W χ T → T.IsDual T' →
      ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * T'.WeilDeligneLFactorInv Φ (1 - s) = T.eps ε Φ D.ψ s * T.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s) := by
    intro D Φ hΦ χ U U' T T' h1 h2 h3 h4 h5 s
    obtain ⟨c, -, hc⟩ := hloc D Φ hΦ
    have := hc χ U U' T T' h1 h2 h3 h4 h5 s
    rwa [const_one hP hSt hL D V W hdet hΦ hc, one_mul] at this
  refine ⟨fun μ hμ => ?_, fun D Φ χ U U' T T' h1 hΦ h2 h3 h4 h5 => g D Φ hΦ χ U U' T T' h1 h2 h3 h4 h5⟩
  obtain ⟨Φ, hΦ⟩ := (Fin1.parameterFacts_holds LocalCorrespondence.dic).phi x
  exact mult_eq hP hL D₀ V W hΦ (g D₀ Φ hΦ) μ hμ

theorem dim_eq {F : Type} [Field F] [NumberField F] {φ ψ : ArtinGalois.Par.Fam F} (h : ArtinGalois.Par.Near φ ψ) : φ.n = ψ.n := by
  have : Infinite (RamanujanSelberg.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, hv⟩ := Filter.Eventually.exists h
  have e := congrFun hv 1
  simpa [LocalCorrespondence.WD.tr] using e

end ArtinGaloisProofs.e_e22

theorem ArtinGalois.LocalConstantReductions.local_comparison_reduction_holds : ArtinGalois.LocalConstantReductions.SmallParameterOfLocalConstants := by
  intro hP _ hSt h21a h21c hDet hLoc a ε r hL F _ _ φ ψ hn hdφ hdψ hg
  have hd := hDet a ε r hL F φ ψ hn hdφ hdψ
  have hl := hLoc a ε r hL F φ ψ hn hg
  obtain ⟨D₀, -⟩ := hP.2.2 F |>.1
  refine ⟨fun v => ?_, fun w hw hp hq => ?_, fun w hw hp hq => ?_⟩
  · obtain ⟨h1, h2⟩ := ArtinGaloisProofs.e_e22.loc_fin hP hSt hL (ArtinGaloisProofs.e_e22.dim_eq hn) (φ.fin v) (ψ.fin v) (hd v)
      (fun D Φ hΦ => hl.1 v D Φ hΦ (hd v)) (D₀ v)
    exact ⟨hd v, h1, h2⟩
  · exact ArtinGaloisProofs.e_e22.eqR h21a h21c hp hq (hl.2.1 w hw)
  · exact ArtinGaloisProofs.e_e22.eqC h21a h21c hp hq (hl.2.2 w hw)
end
