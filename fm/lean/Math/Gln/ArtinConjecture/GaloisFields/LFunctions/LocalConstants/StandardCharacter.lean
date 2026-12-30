import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.AdditiveCharacters
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.e_loc

theorem circ_finprod {ι : Type} (f : ι → Circle) : ((∏ᶠ i, f i : Circle) : ℂ) = ∏ᶠ i, (f i : ℂ) :=
  Circle.coeHom.map_finprod_of_injective Circle.coe_injective f

theorem prod_iff {F : Type} [Field F] [NumberField F] (ψ : ∀ v : RamanujanSelberg.Pl F, AddChar (LocalCorrespondence.lf v).K Circle) (y : F) :
    (∏ᶠ v : RamanujanSelberg.Pl F, ψ v (algebraMap F (LocalCorrespondence.lf v).K y)) * Circle.exp (2 * Real.pi * ((Algebra.trace ℚ F y : ℚ) : ℝ)) = 1 ↔
    (∏ᶠ v : RamanujanSelberg.Pl F, ((ψ v (algebraMap F (LocalCorrespondence.lf v).K y) : Circle) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F y : ℚ) : ℂ)) = 1 := by
  rw [← Circle.coe_inj, Circle.coe_mul, circ_finprod, Circle.coe_exp, Circle.coe_one]
  constructor <;> intro h <;> convert h using 3 <;> push_cast <;> ring

theorem stdEx_of (hLLC : LocalCorrespondence.LLC) : ArtinGalois.DeligneLocalConstants.StdEx := by
  intro F _ _
  have A1 := CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux (F := F) 1
  refine ⟨?_, ?_⟩
  · choose D hD using fun v : RamanujanSelberg.Pl F =>
      (hLLC.2.1.1 (LocalCorrespondence.lf v)).2.1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)
    refine ⟨D, Filter.Eventually.of_forall fun v y hy => by rw [hD v]; exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv v y hy, fun y => ?_⟩
    have h := (CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux (F := F) 1).triv y
    have e : ∀ v : RamanujanSelberg.Pl F, (CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux (F := F) 1).ψ v = (D v).ψ := fun v => by
      rw [hD v]
      ext z
      simp [CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux]
    have hc : ((CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux (F := F) 1).c : F) = 1 := rfl
    simp only [e] at h
    rw [hc, one_mul] at h
    exact (prod_iff (fun v => (D v).ψ) y).1 h
  · intro D hD
    let A : CompletedLFunctionResults.Aux F :=
      { c := 1
        ψ := fun v => (D v).ψ
        cont := fun v => (D v).cont
        unr := hD.1
        triv := fun q => by
          simp only [Units.val_one, one_mul]
          exact (prod_iff (fun v => (D v).ψ) q).2 (hD.2 q)
        Φ := A1.Φ
        frob := A1.frob
        t := A1.t
        pl := A1.pl }
    filter_upwards [LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram (F := F)] with v hv
    obtain ⟨x, hx, hne⟩ := hv.2
    refine ⟨x, by simpa [SymplecticTransfer.qv, LocalCorrespondence.LF.q] using hx, fun h => hne ?_⟩
    have := CompletedLFunctionTheory.StandardAdditiveCharacters.uniq A v x
    simp only [A, Units.val_one, map_one, one_mul] at this
    rw [← this]
    exact h

end ArtinGaloisProofs.e_loc
