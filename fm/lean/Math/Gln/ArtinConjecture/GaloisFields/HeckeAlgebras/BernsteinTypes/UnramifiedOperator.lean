import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinTypes.CharacteristicFunctionAction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinTypes.UnramifiedStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.CongruenceFixedDimension
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Ql)

namespace ArtinGaloisProofs.UnramifiedHeckeOperator

theorem loc_acts {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} (hyp226 : D.Neat) (hNS : D.LevelSupportedAwayFromP)
    {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (h : RamifiedHeckeFunction D c W0) (u : c.O) (hu : u ≠ 0) (hA : IsSupportedAtPlace₂ h w)
    (h0e : ArtinGaloisProofs.LocalHeckeFunction.h0f h w = fun g => if g ∈ IntegralGeneralLinear₃ D w then u else 0)
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (hcu : RamanujanSelberg.IsCuspForm φ) (hsph : ArtinGalois.Aut.Sph φ)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (hσ : ArtinGalois.Aut.Loc w φ σ) :
    (¬ UnrAt w φ → ActsByH h w σ 0) ∧ (UnrAt w φ → ActsNontriviallyOnFixed h w σ) := by
  obtain ⟨R, hR⟩ := ArtinGaloisProofs.LocalHeckeFixedVectors.lr_ex hw h hA
  have hH0 := ArtinGaloisProofs.LocalHeckeFunction.isH0_h0f hw h
  obtain ⟨T, hT⟩ := ArtinGaloisProofs.LocalHeckeFixedVectors.T_ex hH0 hR σ
  have hT' := hT
  rw [h0e] at hT'
  have key := ArtinGalois.Fam.unrLoc_holds B D c hyp226 hNS w hw u hu φ hcu hsph σ hσ T hT'
  refine ⟨fun hn Rs hRs v hv => ?_, fun hy Rs hRs => ?_⟩
  · have hT0 : T = 0 := by
      by_contra hne
      exact hn (key.1 hne)
    rw [sum_T hw h hA σ T hT Rs hRs v hv, hT0, map_zero, zero_smul]
    rfl
  · have hne : T ≠ 0 := key.2 hy
    obtain ⟨v0, hv0⟩ : ∃ v0, T v0 ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hne (LinearMap.ext fun v => by rw [hc v]; rfl)
    refine ⟨(v0 : σ.V), v0.2, ?_⟩
    rw [sum_T hw h hA σ T hT Rs hRs _ v0.2]
    exact fun h' => hv0 (Subtype.ext h')

theorem unramifiedHeckeAction_of (hCO : CountOps) (hL : FormPartLocalHeckeAction) (hNZ : HeckeLocalNonzero) : UnramifiedHeckeAction := by
  intro B D c W0 hyp226 hNS w hw h u hu hh n χ f φ hfin hm hF hsph hE πU hπ
  obtain ⟨c1, h1⟩ := hL B D c W0 hyp226 hNS n χ f φ hfin hm hF hsph hE πU hπ
  obtain ⟨c2, h2⟩ := hNZ B D c W0 hyp226 hNS n χ f φ hfin hm hF hsph hE πU hπ
  obtain ⟨c3, h3⟩ := hCO B D c W0 hyp226 hNS n χ f φ hfin hm hF.2.1 hF.1 hsph hE πU hπ
  refine ⟨c1 + c2 + c3, fun cc hcc o ψ hψ => ?_⟩
  have hA : IsSupportedAtPlace₂ h w := by
    intro g hg w' hne hin
    have hcond : atW D w g ∈ IntegralGeneralLinear₃ D w ∧ ∀ v, v ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g ∈ Ucg (D := D) v) ∧
        (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g = 1) := by
      by_contra hc
      exact hg ((hh g).2 hc)
    exact (hcond.2 w' hne).1 hin
  have h0e : ArtinGaloisProofs.LocalHeckeFunction.h0f h w = fun g => if g ∈ IntegralGeneralLinear₃ D w then u else 0 := by
    funext y
    show h.h (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y) = _
    by_cases hy : y ∈ IntegralGeneralLinear₃ D w
    · rw [if_pos hy]
      refine (hh _).1 ⟨?_, ArtinGaloisProofs.LocalHeckeFunction.loc_cond w y⟩
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]; exact hy
    · rw [if_neg hy]
      refine (hh _).2 fun hc => hy ?_
      have := hc.1
      rwa [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at this
  have hloc := fun σ hσ => loc_acts hyp226 hNS hw h u hu hA h0e hF.1 hsph σ hσ
  constructor
  · rintro ⟨z, hz, hne⟩
    by_contra hU
    have e := h1 cc (by omega) o ψ hψ w hw h hA 0 (fun σ hσ => (hloc σ hσ).1 hU) z hz
    rw [zero_smul] at e
    exact hne e
  · intro hU
    obtain ⟨d, hd, hdim⟩ := ArtinGalois.Fam.formDim_holds B D hyp226 hNS n χ φ hF hsph
    have hpos : 0 < Module.finrank (Ql B.p) (UnitPartEigenspace o D.β) := by
      rw [((h3 cc (by omega) o).1 hF).2 d hdim]
      exact hd
    have hbot : UnitPartEigenspace o D.β ≠ ⊥ := fun hb => by
      rw [hb, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    have hZ : ∃ z ∈ UnitPartEigenspace o D.β, z ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.LocalComponentExistence₂.loc_ex' (⟨D.N, (lastIndex₂ D).pos, φ, hF.1⟩ : RamanujanSelberg.Form D.K) rfl hsph w
    obtain ⟨-, himp⟩ := h2 cc (by omega) o ψ hψ w hw h hA σ hσ hZ
    exact himp ((hloc σ hσ).2 hU)

end ArtinGaloisProofs.UnramifiedHeckeOperator

theorem ArtinGalois.Fam.unramifiedHeckeOfSpherical_holds : ArtinGalois.Fam.UnramifiedHeckeOfSpherical := by
  unfold ArtinGalois.Fam.UnramifiedHeckeOfSpherical
  intro hCO hL hNZ _
  exact ArtinGaloisProofs.UnramifiedHeckeOperator.unramifiedHeckeAction_of hCO hL hNZ

theorem ArtinGalois.Fam.unramifiedHeckeOfSpherical_holds₂ : ArtinGalois.Fam.UnramifiedHeckeOfSpherical := ArtinGalois.Fam.unramifiedHeckeOfSpherical_holds
