import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.TensorEigenvalues
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.entLocA
open ArtinGalois.Aut ArtinGalois.Par Matrix
open LocalCorrespondence (lf WD)

section
variable {F : Type} [Field F] [NumberField F]

theorem sph_of_ofForm {r : LocalCorrespondence.Rec} {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) : Sph f.φ := by
  obtain ⟨-, π, -, hr, -⟩ := h
  exact Filter.Eventually.mono hr.2.2 fun v ⟨b, hb, _⟩ => ⟨b, hb⟩

theorem ofSum_single {r : LocalCorrespondence.Rec} {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) : OfSum r (single f) φ := by
  have hr : (ArtinGalois.Par.single f).r = 1 := rfl
  have hx : ∀ i, (ArtinGalois.Par.single f).x i = 0 := fun _ => rfl
  have : Nonempty (Fin (ArtinGalois.Par.single f).r) := ⟨⟨0, by rw [hr]; exact Nat.one_pos⟩⟩
  refine ⟨fun _ => φ, fun _ => h, fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · refine ⟨by simp [Finset.card_univ, hr], fun _ => 1, ?_, fun _ => ⟨by simp, fun w => ?_⟩⟩
    · simp only [Matrix.mulVecLin_one, LinearMap.range_id]
      exact iSup_const
    · simp [ArtinGalois.Par.single, LocalCorrespondence.LF.nrm]
  · simp only [hx, add_zero, Prod.mk.eta, Multiset.map_id', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hr, one_smul]
  · simp only [hx, Complex.ofReal_zero, add_zero, Prod.mk.eta, Multiset.map_id', Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, hr, one_smul]

theorem fam_iso (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {f : RamanujanSelberg.Form F} {φ ψ : Fam F} (hφ : OfForm r f φ) (hψ : OfForm r f ψ) :
    ∃ h : φ.n = ψ.n, ∀ v, (h ▸ φ.fin v : WD (lf v) ψ.n).Iso (ψ.fin v) :=
  (((hM.comp a ε r hL F (single f) fun _ => sph_of_ofForm hφ).2 φ (ofSum_single hφ)).2.2.2 ψ
    (ofSum_single hψ)).2

end
end ArtinGaloisProofs.entLocA
