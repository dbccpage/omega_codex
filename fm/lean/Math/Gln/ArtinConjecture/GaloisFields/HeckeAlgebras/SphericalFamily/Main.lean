import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalFamily.NormalisingElement
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalFamily.CharpolyContinuity
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open ArtinGalois.AW Polynomial

namespace ArtinGaloisProofs.MeasurableParameterFamily

instance grpBorelK (n : ℕ) (sp : Prop) : BorelSpace (grp n sp) := ⟨rfl⟩

theorem symMeas_grp (n : ℕ) (sp : Prop) (ζ : Circle) (e : grp n sp → Fin (2 * n + 1) → ℂ)
    (he : ∀ o, Matrix.charpoly ((ζ : ℂ) • o.val.val) = ∏ i, (X - C (e o i))) : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.SymMeas e := by
  intro j
  have h : (fun o => (∏ i, (X - C (e o i))).coeff j) =
      fun o : grp n sp => (Matrix.charpoly ((ζ : ℂ) • o.val.val)).coeff j := by
    funext o
    rw [he]
  rw [h]
  apply Continuous.measurable
  exact cont_coeff (fun o : grp n sp => (ζ : ℂ) • o.val.val)
    (Continuous.const_smul (continuous_subtype_val.comp continuous_subtype_val :
      Continuous fun o : grp n sp => (o.val.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) (ζ : ℂ)) j

end ArtinGaloisProofs.MeasurableParameterFamily

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.kFam2_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.WhittakerFamilyOfSymmetricFamily := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.WhittakerFamilyOfSymmetricFamily
  intro hU
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.UnramifiedWhittakerFamily
  intro _hB F k _ _ _ _ _ G Q _hD _hDy n
  obtain ⟨t₁, hNT, ht1⟩ := ArtinGaloisProofs.MeasurableParameterFamily.exists_t Q.D (2 * n + 1)
  refine ⟨t₁, hNT.1, fun h => ht1 (by unfold ArtinGalois.EllipticWhittakerLocal.SplitAdditiveCharactersUnramified at h; exact h.1), hNT.2, ?_⟩
  intro sp _hsp ζ
  choose e he1 he2 he3 using fun o : grp n sp => ArtinGaloisProofs.MeasurableParameterFamily.eig n sp ζ o
  have hsm := ArtinGaloisProofs.MeasurableParameterFamily.symMeas_grp n sp ζ e he2
  obtain ⟨τ₁, τ₂, W₁, W₂, hS, h1, hcs, hmeas, htemp, hwh, hdual, hunr, descentField2, hg1, hg2⟩ :=
    hU k Q.w Q.D (2 * n + 1) (by omega) t₁ hNT (grp n sp) e hsm he1
  refine ⟨τ₁, τ₂, W₁, W₂, e, ?_, htemp, hwh, hdual, ?_, fun r σ₁ σ₂ s => descentField2 Q.D Q.Dm r σ₁ σ₂ s, hg1, hg2⟩
  · unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.FamHyp
    exact ⟨fun o u g hu hu1 => ⟨(hS o).1.1 u g hu hu1, (hS o).2.1 u g hu hu1⟩,
      fun o g h hh => ⟨(hS o).1.2.1 g h hh, (hS o).2.2.1 g h hh⟩, h1, hcs,
      fun o g y => ⟨(hS o).1.2.2 g y, (hS o).2.2.2 g y⟩, he2, hmeas⟩
  · intro o
    have h2 : (fun m : ℕ => (((ζ : ℂ) • o.val.val) ^ m).trace) = fun m => ∑ i, e o i ^ m := funext (he3 o)
    rw [h2]
    exact hunr o
