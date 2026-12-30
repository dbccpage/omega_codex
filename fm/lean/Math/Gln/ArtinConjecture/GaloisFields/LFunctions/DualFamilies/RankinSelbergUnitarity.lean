import Gln.ArtinConjecture.GaloisFields.LFunctions.DualFamilies.FrobeniusRoots
import Gln.ArtinConjecture.GaloisFields.Assembly.StrongArtinGalois.ExactInduction
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.dualConj
open ArtinGalois ArtinGalois.Aut ArtinGalois.Par

theorem small_of {F : Type} [Field F] [NumberField F] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main)
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form F} {φ : Fam F} (hf : Sph f.φ) (hφ : OfForm r f φ) : Small φ := by
  refine hM.small a ε r hL F (Par.single f) φ (ArtinGaloisProofs.StrongArtinGaloisFamilies.single_sum hf) ⟨fun _ => φ, fun _ => hφ, fun w => ?_,
    fun w hw => ?_, fun w hw => ?_⟩
  · refine ⟨show φ.n = ∑ _i : Fin 1, φ.n by simp, fun _ => 1, ?_, fun i => ⟨by simp, fun u => by simp [Par.single, LocalCorrespondence.LF.nrm]⟩⟩
    refine eq_top_iff.2 (le_trans ?_ (le_iSup _ (0 : Fin 1)))
    simp
  · show φ.re w hw = ∑ _i : Fin 1, (φ.re w hw).map fun c => (c.1, c.2 + (0 : ℝ))
    simp
  · show φ.co w hw = ∑ _i : Fin 1, (φ.co w hw).map fun c => (c.1, c.2 + ((0 : ℝ) : ℂ))
    simp

end ArtinGaloisProofs.dualConj

theorem ArtinGalois.DualConjugateEpsilonInputs.dualConjN_holds : ArtinGalois.DualConjugateEpsilonInputs.DualConjN := by
  unfold ArtinGalois.DualConjugateEpsilonInputs.DualConjN
  intro _hT hM
  unfold ArtinGalois.DualConjugateEpsilonShape.DualConj ArtinGalois.Par.AllL ArtinGalois.Par.AllF
  intro a ε r hL F _ _ f g η η' hf hg hrs hd'
  obtain ⟨φ, ψ, ψ', hφ, hψ, hd, ht⟩ := hrs
  have hSφ := ArtinGaloisProofs.dualConj.small_of hM hL hf hφ
  have hSψ := ArtinGaloisProofs.dualConj.small_of hM hL hg hψ
  refine ⟨fun v Φ s => ?_, fun s => ArtinGaloisProofs.dualConj.invLFactorInfinite_dual hSφ hSψ hd ht hd' s⟩
  obtain ⟨hn, hdv, -, -⟩ := hd'
  obtain ⟨hm, hdψ, -, -⟩ := hd
  exact ArtinGaloisProofs.dualConj.all_deg (η.fin v) (η'.fin v)
    (fun Φ hΦ s => ArtinGaloisProofs.dualConj.fin_frob (hSφ.1 v) (hSψ.1 v) hm (hdψ v) (ht.1 v) hn (hdv v) Φ hΦ s) Φ s
