import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.RamifiedTwist
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part03
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_st
open LocalCorrespondence LocalCorrespondence.LF

theorem st_of (hFC : ArtinGalois.WeilRepBoundedConductorFiniteness.FinCond) (hCs : WeilDeligneDictionary.Conductors) : ArtinGalois.LocalGlobalCompatibilityInputs.DeligneHenniartStability := by
  intro a ε r hL x D n c
  have hW : ArtinGalois.EL.WDa := ArtinGalois.EL.weilRepFirstReduction_holds (LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
  obtain ⟨ℓ, hℓ⟩ := hCs.2.1 x D
  have hC := (hCs.2.2 a ε r hL).1
  obtain ⟨K, dK, R, -, hR⟩ := hFC a ε r hL x D n (c + 2 * n * ℓ.natAbs)
  obtain ⟨M⟩ := Fin0.modelNonempty_holds x
  have g := (Fin1.parameterFacts_holds dic).good x M D.ψ D.cont D.ne
  obtain ⟨N, hN2, hN⟩ := sum_stab g dK (fun j => (M.fl (R j)).ρ) (fun j => (M.fl (R j)).smooth)
  refine ⟨N, fun V V' U U' χ Φ hV hV' hdet hχ hdeep hU hU' hΦ s => ?_⟩
  have hc : N ≤ WeilDeligneTheory.cond M.pt (αM M χ) := cond_ge M χ hχ (by omega) hdeep
  have hd := (WeilDeligneTheory.psi'.sd M.pt _ g).1
  obtain ⟨γ, hγ⟩ := (ClassFieldsTheory.stab M.pt _ _ (αM M χ) g hd (αM_cont M χ hχ) (by omega)).1
  obtain ⟨w, rfl⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity M.pt γ
  have S := side hL hW hC D hℓ R hR M hN2 hN V hV χ hχ hc w hγ U hU Φ hΦ s
  have S' := side hL hW hC D hℓ R hR M hN2 hN V' hV' χ hχ hc w hγ U' hU' Φ hΦ s
  refine ⟨S.1, S'.1, ?_⟩
  rw [S.2, S'.2, hdet]

end ArtinGaloisProofs.e_st
