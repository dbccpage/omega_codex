import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.StandardAdditiveCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.StandardCharacter
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.stdExC

variable {F : Type} [Field F] [NumberField F]

theorem one_lt_residueCard₁₆ (v : RamanujanSelberg.Pl F) : (1 : ℝ) < SymplecticTransfer.qv v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.1 v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold SymplecticTransfer.qv
  exact_mod_cast this

theorem ex_cond (v : RamanujanSelberg.Pl F) (ψ : AddChar (LocalCorrespondence.lf v).K Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    ∃ c : ℤ, ∀ n : ℤ, (∀ y : (LocalCorrespondence.lf v).K, ‖y‖ ≤ ((LocalCorrespondence.lf v).q : ℝ) ^ n → ψ y = 1) ↔ n ≤ c := by
  obtain ⟨c, hlo, x, hx, hne⟩ := SymplecticTransfer.exists_conductor (F := F) (v := v) ψ hc h1
  refine ⟨c, fun n => ⟨fun h => ?_, fun h y hy => hlo y (le_trans hy ?_)⟩⟩
  · by_contra hn
    exact hne (h x (le_trans hx (zpow_le_zpow_right₀ (one_lt_residueCard₁₆ v).le (by omega : c + 1 ≤ n))))
  · exact zpow_le_zpow_right₀ (one_lt_residueCard₁₆ v).le h

theorem main : ∃ (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (LocalCorrespondence.lf v)) (cD : RamanujanSelberg.Pl F → ℤ),
    ArtinGalois.Par.StdPsi D ∧
    (∀ v (n : ℤ), (∀ y : (LocalCorrespondence.lf v).K, ‖y‖ ≤ ((LocalCorrespondence.lf v).q : ℝ) ^ n → (D v).ψ y = 1) ↔ n ≤ cD v) ∧
    (∀ v, 0 ≤ cD v) ∧ {v | cD v ≠ 0}.Finite := by
  choose D hD using fun v : RamanujanSelberg.Pl F =>
    (LocalCorrespondence.local_langlands_aux_statement_holds (LocalCorrespondence.lf v)).2 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)
  choose cD hcD using fun v : RamanujanSelberg.Pl F => ex_cond v (D v).ψ (D v).cont (D v).ne
  have h0 : ∀ v (y : (LocalCorrespondence.lf v).K), ‖y‖ ≤ 1 → (D v).ψ y = 1 := fun v y hy => by
    rw [hD v]; exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv v y hy
  have hnn : ∀ v, 0 ≤ cD v := fun v => (hcD v 0).1 fun y hy => h0 v y (by simpa using hy)
  refine ⟨D, cD, ⟨Filter.Eventually.of_forall h0, fun y => ?_⟩, hcD, hnn, ?_⟩
  · have h := (CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux (F := F) 1).triv y
    have e : ∀ v : RamanujanSelberg.Pl F, (CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux (F := F) 1).ψ v = (D v).ψ := fun v => by
      rw [hD v]
      ext z
      simp [CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux]
    have hc : ((CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux (F := F) 1).c : F) = 1 := rfl
    simp only [e] at h
    rw [hc, one_mul] at h
    exact (ArtinGaloisProofs.e_loc.prod_iff (fun v => (D v).ψ) y).1 h
  · refine (Filter.eventually_cofinite.1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram (F := F))).subset fun v hv hu => hv ?_
    refine le_antisymm ?_ (hnn v)
    by_contra hlt
    obtain ⟨x, hx, hne⟩ := hu.2
    refine hne ?_
    rw [← hD v]
    exact (hcD v 1).2 (by omega) x (by simpa [SymplecticTransfer.qv, LocalCorrespondence.LF.q] using hx)

end ArtinGaloisProofs.stdExC

theorem ArtinGalois.FamilyConductorBounds.stdExC_holds : ArtinGalois.FamilyConductorBounds.StdExC := by
  unfold ArtinGalois.FamilyConductorBounds.StdExC
  intro F _
  exact ArtinGaloisProofs.stdExC.main

end
