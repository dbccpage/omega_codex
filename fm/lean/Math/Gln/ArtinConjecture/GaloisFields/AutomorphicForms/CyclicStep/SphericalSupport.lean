import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.WeakBaseChangeTower
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.suppK1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open DworkFamily.St (Fld)

theorem sph_of_member {k : Fld} [NumberField k] [IsCMField k] (Tw : ArtinGalois.FieldTowers.Tower2 k) {e : ℕ} {t : Tw.Dat}
    {f : RamanujanSelberg.Form k} (hf : Tw.Member e t f) : Sph f.φ := by
  refine eventually_cofinite.2 ((Tw.S).finite_toSet.subset ?_)
  intro v hv
  by_contra h
  exact hv ⟨t ⟨v, h⟩, hf.2.2.1 ⟨v, h⟩⟩

theorem datum_sum_single {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) : isobaricSumDatum (single f) = cuspFormDatum f := by
  funext v m
  show ∑ i : Fin 1, ((RamanujanSelberg.q v ^ (-((0 : ℝ) * m)) : ℝ) : ℂ) * cuspFormDatum f v m = cuspFormDatum f v m
  simp

theorem sumParameter_single {F : Type} [Field F] [NumberField F] (r : LocalCorrespondence.Rec) (v : RamanujanSelberg.Pl F) (f : RamanujanSelberg.Form F)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n) (hσ : Loc v f.φ σ) : IsobaricHasFiniteParameter r v (single f) (r _ f.n σ) := by
  show ∃ U : ∀ i : Fin 1, LocalCorrespondence.WD (LocalCorrespondence.lf v) f.n, (∀ i, HasFiniteLocalParameter r v f.φ (U i)) ∧
    LocalCorrespondence.WD.IsSum U (fun _ => ((0 : ℝ) : ℂ)) (r _ f.n σ)
  refine ⟨fun _ => r _ f.n σ, fun _ => ⟨σ, hσ, 1, by simp, fun w => by simp⟩, ?_⟩
  refine ⟨by simp, fun _ => (1 : Matrix (Fin f.n) (Fin f.n) ℂ), ?_, fun _ => ⟨by simp, fun w => ?_⟩⟩
  · simp [Matrix.mulVecLin_one]
  · simp [LocalCorrespondence.LF.nrm]

end ArtinGaloisProofs.suppK1

theorem ArtinGalois.TopFieldSteps.suppK1_holds : ArtinGalois.TopFieldSteps.SuppK1 := by
  unfold ArtinGalois.TopFieldSteps.SuppK1
  intro _hIns hX hSE _hT _hLLC k k' L K _ _ _ _ hS Tw hBk k1 _ _ h1 hBk1 hst e t _hMem f hf
  have hsph : ArtinGalois.Aut.Sph f.φ := ArtinGaloisProofs.suppK1.sph_of_member Tw hf
  have hA : ArtinGalois.Pair.IsSum (ArtinGalois.Par.single f) := ⟨fun _ => rfl, fun _ => hsph⟩
  obtain ⟨hE, _, A1, hA1, hae⟩ := ArtinGaloisProofs.suppK1.up_steps hSE (ArtinGalois.Par.single f) hA hst
  letI := ArtinGalois.alg h1
  have hae1 : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum A1) (ArtinGalois.Pair.res k1 (ArtinGalois.Pair.isobaricSumDatum (ArtinGalois.Par.single f))) := hae
  have hae2 : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum A1) (ArtinGalois.Pair.res k1 (ArtinGalois.Pair.cuspFormDatum f)) := by
    rw [← ArtinGaloisProofs.suppK1.datum_sum_single f]; exact hae1
  refine ⟨A1, hA1, ?_, ?_⟩
  · obtain ⟨-, -, -, hev⟩ := (ArtinGaloisProofs.WeakTransferDataEquality.weakBaseChange_iff_ae f A1 hsph hA1).2 hae2
    unfold ArtinGalois.EntirenessBoundedConductor.IsBC
    filter_upwards [hev] with w hw v hv
    exact hw _ (hv ▸ hf.2.2.1 v)
  · intro a ε r hL w v1 hv1 j1 hj1 σ hσ
    subst hv1
    exact hX k k1 h1 hBk hBk1 (ArtinGalois.Par.single f) A1 hA hA1 hae1 a ε r hL v1 j1 hj1 f.n (r _ f.n σ)
      (ArtinGaloisProofs.suppK1.sumParameter_single r _ f σ hσ)
