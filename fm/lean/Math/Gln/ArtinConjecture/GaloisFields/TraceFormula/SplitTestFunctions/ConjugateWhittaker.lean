import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovWitnesses
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitRieszRepresentative
open ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

theorem reducedSubspace_of {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k] {N : ℕ} (w : RamanujanSelberg.Pl k)
    (hne : ArtinGalois.PW.conjOf w ≠ w)
    (e : IsDedekindDomain.HeightOneSpectrum.adicCompletion k (ArtinGalois.PW.conjOf w) ≃+*
      IsDedekindDomain.HeightOneSpectrum.adicCompletion k w)
    (he : cjE w (ArtinGalois.PW.conjOf w) = some e)
    (Wa Wb : GL (Fin N) (IsDedekindDomain.HeightOneSpectrum.adicCompletion k w) → ℂ) :
    ∃ F : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ, F w = Wa ∧ ConjugateWhittakerFunction w F = Wb := by
  let G2 : GL (Fin N) ((ArtinGalois.PW.conjOf w).adicCompletion k) → ℂ :=
    fun y => Wb (Matrix.GeneralLinearGroup.map e.toRingHom y)
  let F0 : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ := fun _ _ => 0
  refine ⟨Function.update (Function.update F0 (ArtinGalois.PW.conjOf w) G2) w Wa, by simp, ?_⟩
  funext y
  unfold ConjugateWhittakerFunction
  rw [he]
  simp only [Function.update_of_ne hne, Function.update_self, G2]
  congr 1
  ext i j
  simp

end ArtinGaloisProofs.SplitRieszRepresentative
