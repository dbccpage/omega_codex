import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.CharacterSumsLocal
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.SumParameterComparison
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.AbelianTwists.CharacterMultiplicities
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.FinitePlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
noncomputable section
namespace ArtinGaloisProofs.step2c2
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem main (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hO : ArtinGalois.E.Ops) (hC : ArtinGalois.CyclicLayerMultiplicity.CycMultR) :
    ArtinGalois.SupportRestrictionCharacters.Step2c := by
  unfold ArtinGalois.SupportRestrictionCharacters.Step2c
  intro a ε r hL F K _ _ _ _ _ _hTC hG hp A A' hA hA' hAE w j hj m V hV hSC
  have hSD := ArtinGalois.BrauerParameterFamilies.sumParameterComponentOfInputs_holds hT
  have hW : ArtinGalois.EL.WDa := ArtinGalois.EL.weilRepFirstReduction_holds hM.llc
  have hs : ∀ g', ∃ g, j.Im g' g := fun g' => ArtinGaloisProofs.WeilDeligneProjectionFormula.im_ex hM.llc.2.1 _ _ j g'
  obtain ⟨φ, hφ⟩ := (hM.comp a ε r hL F A hA.2).1
  obtain ⟨hm, hiso⟩ := (hSD a ε r hL F A φ hA.2 hφ (w.under (𝓞 F))).2 m V hV
  subst hm
  have hiso' : (φ.fin (w.under (𝓞 F))).Iso V := hiso
  obtain ⟨ψ, hψ⟩ := (hM.comp a ε r hL K A' hA'.2).1
  obtain ⟨θ, hθ⟩ := ((hO.1 a ε r hL F K).1 φ φ).2.2.2.2
  obtain ⟨hXn, hmult⟩ := hC a ε r hL F K hG hp A A' hA hA' hAE φ θ ψ hφ hθ hψ
  have hSDψ := (hSD a ε r hL K A' ψ hA'.2 hψ w).1
  have hmw := hmult w j hj
  obtain ⟨hθn, hθres, -⟩ := hθ
  have hRes0 := hθres w j hj
  clear hθres hmult
  cases θ with
  | mk nθ finθ reθ coθ dimRθ dimCθ unrθ =>
  cases ψ with
  | mk nψ finψ reψ coψ dimRψ dimCψ unrψ =>
  simp only at hθn hXn hRes0 hSDψ hmw
  subst hθn
  subst hXn
  have hRes : WD.IsRes j (φ.fin (w.under (𝓞 F))) (finθ w) := hRes0
  obtain ⟨χ, Y, hY⟩ := hSC
  obtain ⟨X, hX⟩ := isRes_forgetMonodromy_of_iso hiso' hRes
  have hZ := conj_res χ Y hY X hX
  have hD : ∀ g', ∃ d : Fin φ.n → ℂˣ, (zN (finθ w)).ρ g' * (X * Y).val = (X * Y).val * Matrix.diagonal fun b => (d b : ℂ) :=
    fun g' => by
      obtain ⟨g, hg⟩ := hs g'
      exact ⟨fun b => χ b g, hZ g' g hg⟩
  have hrc : ∀ b g' g, j.Im g' g → rc (zN (finθ w)) (X * Y) hD b g' = χ b g := by
    intro b g' g hg
    have e := diag_cancel (X * Y) ((rc_spec (zN (finθ w)) (X * Y) hD g').symm.trans (hZ g' g hg))
    exact Units.ext (congrFun e b)
  have habel : Abel (zN (finθ w)) := abel_res hs χ Y hY X hX
  have hall := mult_all' (zN (finθ w)) (X * Y) hD (finψ w)
    (fun b => hmw (χ b) _ (chr_open V χ Y hY b) (hrc b))
  have htr := ArtinGaloisProofs.AbelianParameterMultiplicities.tr_of_mult hW (finψ w) (zN (finθ w)) habel (fun μ _ => hall μ)
  obtain ⟨h, g, hg⟩ := (hW (lf w)).1 φ.n φ.n (finψ w) (zN (finθ w)) htr
  have hg' : ∀ u, (finψ w).ρ u * g.val = g.val * (finθ w).ρ u := hg
  refine ⟨finψ w, ⟨g * X, fun u' u hu => ?_⟩, hSDψ⟩
  rw [Units.val_mul, ← Matrix.mul_assoc, hg' u', Matrix.mul_assoc, hX u' u hu, Matrix.mul_assoc]

end ArtinGaloisProofs.step2c2
