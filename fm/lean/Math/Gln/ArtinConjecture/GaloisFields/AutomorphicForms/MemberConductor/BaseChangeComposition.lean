import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberConductor.RankEquality
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.memCondJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

def HasWeakBaseChange (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] : Prop :=
  ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A → ∃ A' : RamanujanSelberg.RealIsobaricSum L, IsSum A' ∧ EqAtAlmostAllPlaces (isobaricSumDatum A') (res L (isobaricSumDatum A))

def BaseChangeConductorBound₂ (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (w : RamanujanSelberg.Pl L) : Prop :=
  ∀ n : ℕ, ∃ C : ℕ, ∀ (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum L) (φ : Fam F) (X : Fam L), IsSum A → IsSum A' →
    EqAtAlmostAllPlaces (isobaricSumDatum A') (res L (isobaricSumDatum A)) → OfSum r A φ → OfSum r A' X → φ.n = n →
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w) ≤ w.asIdeal.ramificationIdx (𝓞 F) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (w.under (𝓞 F))) + C

def HasBaseChangeWithConductorBound (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] : Prop := HasWeakBaseChange F L ∧ ∀ w : RamanujanSelberg.Pl L, BaseChangeConductorBound₂ ε r F L w

theorem step {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hEx : ArtinGalois.BoundedStepLemmas.StepEx)
    (hCd : ArtinGalois.BoundedStepLemmas.StepCond) {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (htc : IsTotallyComplex F) (hg : IsGalois F L) (hp : (Module.finrank F L).Prime) : HasBaseChangeWithConductorBound ε r F L := by
  refine ⟨fun A hA => hEx F L htc hg hp A hA, fun w n => ?_⟩
  obtain ⟨C, hC⟩ := hCd a ε r hL F L htc hg hp n w
  refine ⟨C, fun A A' φ X hA hA' hAE hφ hX hn => ?_⟩
  have hb := hC A A' φ X hA hA' hAE hφ hX hn
  have h1 := Int.le_natAbs (a := ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w) : ℤ) -
    (w.asIdeal.ramificationIdx (𝓞 F) : ℤ) * (ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (w.under (𝓞 F))) : ℤ)))
  have h2 : (ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w) : ℤ) ≤
      ((w.asIdeal.ramificationIdx (𝓞 F) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (w.under (𝓞 F))) + C : ℕ) : ℤ) := by
    push_cast
    have : ((((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w) : ℤ) -
      (w.asIdeal.ramificationIdx (𝓞 F) : ℤ) * (ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (w.under (𝓞 F))) : ℤ)).natAbs : ℕ) : ℤ) ≤ C :=
      by exact_mod_cast hb
    linarith
  exact_mod_cast h2

theorem comp {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hC : ArtinGalois.LocalGlobalCompatibilityInputs.Comp)
    {F M L : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra F M] [Algebra M L] [Algebra F L] [IsScalarTower F M L]
    (h1 : HasBaseChangeWithConductorBound ε r F M) (h2 : HasBaseChangeWithConductorBound ε r M L) : HasBaseChangeWithConductorBound ε r F L := by
  have hex : HasWeakBaseChange F L := fun A hA => by
    obtain ⟨A', hA', e1⟩ := h1.1 A hA
    obtain ⟨A'', hA'', e2⟩ := h2.1 A' hA'
    refine ⟨A'', hA'', ae_trans e2 ?_⟩
    rw [← res_res (M := M) (isobaricSumDatum A)]
    exact ae_res e1
  refine ⟨hex, fun w n => ?_⟩
  obtain ⟨C2, hC2⟩ := h2.2 w n
  obtain ⟨C1, hC1⟩ := h1.2 (w.under (𝓞 M)) n
  refine ⟨w.asIdeal.ramificationIdx (𝓞 M) * C1 + C2, fun A A'' φ X hA hA'' hAE hφ hX hn => ?_⟩
  obtain ⟨A', hA', e1⟩ := h1.1 A hA
  obtain ⟨φ', hφ'⟩ := (hC a ε r hL M A' hA'.2).1
  have hn' : φ'.n = n := by
    rw [((hC a ε r hL M A' hA'.2).2 φ' hφ').1, rank_eq hA hA' e1, ← hn,
      ((hC a ε r hL F A hA.2).2 φ hφ).1]
  have e2 : EqAtAlmostAllPlaces (isobaricSumDatum A'') (res L (isobaricSumDatum A')) := by
    refine ae_trans hAE (ae_symm ?_)
    rw [← res_res (M := M) (isobaricSumDatum A)]
    exact ae_res e1
  have b2 := hC2 A' A'' φ' X hA' hA'' e2 hφ' hX hn'
  have b1 := hC1 A A' φ φ' hA hA' e1 hφ hφ' hn
  rw [under_under] at b1
  rw [ram_tower (M := M) w]
  calc ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w) ≤ w.asIdeal.ramificationIdx (𝓞 M) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ'.fin (w.under (𝓞 M))) + C2 := b2
    _ ≤ w.asIdeal.ramificationIdx (𝓞 M) * ((w.under (𝓞 M)).asIdeal.ramificationIdx (𝓞 F) *
        ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (w.under (𝓞 F))) + C1) + C2 := by gcongr
    _ = _ := by ring
end ArtinGaloisProofs.memCondJ
