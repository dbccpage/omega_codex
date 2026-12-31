import Gln.ArtinConjecture.GaloisFields.Families.LocalComponents.GenericComponent
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerMemberLocalComponents
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs.FamilyCount ArtinGalois.AutomorphicHeckeAnalysis.MemK2

theorem head_of_key (hT : TowerComponentsTempered) (hD : SupercuspidalUnitaryConjugateDual) (hTD : KTwDual) (hL : FiniteSupercuspidalList) : ArtinGalois.ConditionalImplications.MembershipOfSchurOrthogonality := by
  intro hSch
  show ArtinGalois.AutomorphicHeckeAnalysis.Sx.MemberLocalComponents
  intro hIn tr hMS hNP hOne hsl hE1 hEP sphericalCuspFormTranslate_holds hSCF
  have pre : Pre := ⟨hIn, tr, hMS, hNP, hOne, hsl, hE1, hEP, sphericalCuspFormTranslate_holds, hSCF⟩
  intro k _ _ k' L K _ _ hS T gc hk g n hn Tw hN v h hv
  obtain ⟨hw, hDn, hDy, -⟩ := g.hs v h
  have hvS : v.1 ∈ Tw.S := Finset.mem_subtype.1 hv
  have hwS : (g.Qs v h).w ∈ Tw.S := by rw [hw]; exact hvS
  have llc : LocalCorrespondence.LLC := tr.llc
  have hpos : 0 < 2 * n + 1 := Nat.succ_pos _
  have fam : ∀ i : ArtinGalois.PW.Fam Tw, ∃ (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)) (t0 : Tw.Dat)
      (φ0 : RamanujanSelberg.G k (2 * n + 1) → ℂ) (c0 : RamanujanSelberg.IsCuspForm φ0),
      Tw.Member i.1 t0 ⟨2 * n + 1, Nat.succ_pos _, φ0, c0⟩ ∧ ArtinGalois.Aut.Loc (g.Qs v h).w φ0 σ₁ ∧ Good σ₁ ∧
      (∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ, Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ →
        ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁) ∧
      σ₁.IsDual σ₂ ∧ σ₂.Generic ∧ (∃ ω : (g.Qs v h).x.Kˣ →* ℂˣ, σ₂.IsCentralCharacter ω ∧ ∀ z, ‖(ω z : ℂ)‖ = 1) ∧
      (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → (r (g.Qs v h).x (2 * n + 1) σ₂).IsTemperedParameter) := by
    intro i
    obtain ⟨σ₁, t0, φ0, c0, hm0, hl0, hg, hall⟩ := fam_sigma hT pre hk hN hwS i
    obtain ⟨σ₂, hd, hg2, hc2, ht2⟩ := hD llc _ _ σ₁ hpos hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    exact ⟨σ₁, σ₂, t0, φ0, c0, hm0, hl0, hg, hall, hd, hg2, hc2, ht2⟩
  have dist : ∀ σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1), Good σ₁ → σ₁.IsDual σ₂ → (g.Qs v h).Dist σ₁ σ₂ :=
    fun σ₁ σ₂ hg hd => (hSch _ _ g.G (g.Qs v h) (2 * n) hDn hDy σ₁ σ₂ hg.1 hd hg.2.2.1).1
  by_cases hd : (g.Qs v h).w ∈ Tw.Sd
  · refine ⟨0, Fin.elim0, fun j => j.elim0, fun i => ?_⟩
    obtain ⟨σ₁, σ₂, t0, φ0, c0, hm0, hl0, hg, hall, hdu, hg2, hc2, ht2⟩ := fam i
    refine ⟨σ₁, σ₂, hall, hg.2.1, hg2, dist σ₁ σ₂ hg hdu, hdu, hc2,
      fun a ε r hL => ⟨hg.2.2.2 a ε r hL, ht2 a ε r hL⟩, fun _ => ell_of sphericalCuspFormTranslate_holds hsl hm0 hd hl0, fun hnd => ?_⟩
    exact absurd (hw ▸ hd) hnd
  · have hwf : (g.Qs v h).w ∈ Tw.Sf := (Finset.mem_union.1 hwS).resolve_left hd
    obtain ⟨M, τ, hτm, hτc⟩ := hL pre k hk Tw n hN (g.Qs v h).w hwf
    have hgood : ∀ j, Good (τ j) := fun j => by
      obtain ⟨e, t, φ, hφ, hm, hl⟩ := hτm j
      exact good_of hT pre hk hN hm hwS hl
    choose σ2 hσ2 using fun j => hD llc _ _ (τ j) hpos (hgood j).1 (hgood j).2.1 (hgood j).2.2.1 (hgood j).2.2.2
    refine ⟨M, fun j => (τ j, σ2 j), fun j => ⟨(hgood j).1, (hgood j).2.1, (hσ2 j).2.1,
      dist (τ j) (σ2 j) (hgood j) (hσ2 j).1⟩, fun i => ?_⟩
    obtain ⟨σ₁, σ₂, t0, φ0, c0, hm0, hl0, hg, hall, hdu, hg2, hc2, ht2⟩ := fam i
    obtain ⟨j, χ, hχ, htw⟩ := hτc i.1 t0 φ0 c0 hm0 σ₁ hl0
    refine ⟨σ₁, σ₂, hall, hg.2.1, hg2, dist σ₁ σ₂ hg hdu, hdu, hc2,
      fun a ε r hL => ⟨hg.2.2.2 a ε r hL, ht2 a ε r hL⟩, fun hsd => absurd (hw ▸ hsd) hd, fun _ => ?_⟩
    exact ⟨hg.1, j, χ, hχ, htw, hTD llc _ _ (τ j) σ₁ (σ2 j) σ₂ χ hχ htw (hσ2 j).1 hdu⟩

end ArtinGaloisProofs.TowerMemberLocalComponents
