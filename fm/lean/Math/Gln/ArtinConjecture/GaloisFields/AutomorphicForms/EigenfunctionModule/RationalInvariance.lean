import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.EigenfunctionModule
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenfunctionModule₂
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

theorem e_rat {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ} (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r)
    (hE : RamanujanSelberg.IsAdelicModelComparison e) (γ : GL (Fin r) k) :
    e (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ k _ γ := by
  obtain ⟨h1, h2, h3⟩ := hE (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ)
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · exact (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2).elim
  · rw [h2 w]
    ext i j
    simp [AutomorphicRepresentationsGL.rationalToAdelicGL₄, AutomorphicRepresentationsGL.coE, RamanujanSelberg.evI]
    have := InfinitePlace.Completion.extensionEmbedding_coe w.1 ((WithAbs.equiv w.1.1).symm (γ.val i j))
    exact this
  · rw [h3]
    exact Units.ext (Matrix.ext fun i j => rfl)

theorem moRat : ArtinGalois.AutomorphicHeckeAnalysis.Mo.RationalInvarianceTransport := by
  intro k _ _ _ r Z hr e φ hE hφ γ a
  rw [← e_rat e hE γ, map_mul, e.symm_apply_apply]
  exact hφ ⟨_, γ, rfl⟩ _

end ArtinGaloisProofs.EigenfunctionModule₂
