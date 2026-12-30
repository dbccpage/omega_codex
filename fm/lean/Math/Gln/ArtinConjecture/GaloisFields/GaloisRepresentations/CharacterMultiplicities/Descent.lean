import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CharacterMultiplicities.CompositeExtensions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CharacterMultiplicities.RankArgument
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.PlacesAbovePrime
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.LocalParameterComposite
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)

theorem multOf_iso {r : LocalCorrespondence.Rec} {F L : DworkFamily.St.Fld} [NumberField F] [NumberField L]
    {A : RamanujanSelberg.RealIsobaricSum F} {u : RamanujanSelberg.Pl F} {m : ℕ} {X Y : LocalCorrespondence.WD (lf u) m} (hX : ArtinGalois.CharacterMultiplicity.MultOf r F L A u X) (hi : Y.Iso X) :
    ArtinGalois.CharacterMultiplicity.MultOf r F L A u Y := by
  intro M _ hM hl SM hSM hae ψ hψ w e hw he U hU
  exact hX M hM hl SM hSM hae ψ hψ w e hw he U (isRes_iso_left hi hU)

theorem multiplicity_layers_eq_restrict_parameter (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hBC : ArtinGalois.CharacterMultiplicity.BrauerCoreM) (hLM : ArtinGalois.CharacterMultiplicity.LayerMult)
    (hLF : ArtinGalois.AutomorphicHeckeAnalysis.LocFinF) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (F L : DworkFamily.St.Fld)
    [NumberField F] [NumberField L] (h : F ≤ L) (hfin : FiniteDimensional ℚ L) (hgal : letI := ArtinGalois.alg h; IsGalois F L)
    (A : RamanujanSelberg.RealIsobaricSum F) (hA : IsSum A) (hlay : ArtinGalois.BrauerParameterFamilies.Layers F L A) (u : RamanujanSelberg.Pl F) (hunr : ArtinGalois.BrauerParameterFamilies.UnrIn F L h u)
    (φ : Fam F) (hφ : OfSum r A φ) (hχ : ∃ χ : Fin φ.n → LocalCorrespondence.WD (lf u) 1, LocalCorrespondence.WD.IsSum χ 0 (φ.fin u)) :
    ArtinGalois.CharacterMultiplicity.MultOf r F L A u (φ.fin u) := by
  have hrank : A.rank = φ.n := ((hM.comp a ε r hL F A hA.2).2 φ hφ).1.symm
  obtain ⟨X, hXs, hXm⟩ := hLM a ε r hL F L h hfin hgal A hA hlay u hunr φ.n hrank
  have hmult := hBC a ε r hL F L h hfin hgal A hA hlay u hunr φ hφ X hXm
  have hsmall : SmallF (φ.fin u) := (hT.small a ε r hL F A φ hA hφ).1 u
  obtain ⟨χ, hχ⟩ := hχ
  have hiso : (φ.fin u).Iso X := hLF (lf u) ((hT.llc.2.1.1 (lf u)).2.2) φ.n χ (φ.fin u) X hχ hsmall hXs hmult
  exact multOf_iso hXm hiso

theorem multiplicity_descent_to_subfield (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hO : ArtinGalois.E.Ops) (hBC : ArtinGalois.CharacterMultiplicity.BrauerCoreM)
    (hLF : ArtinGalois.AutomorphicHeckeAnalysis.LocFinF) (hIS : ArtinGalois.BrauerLocalParameter.ImSurj) (hSD : ArtinGalois.BrauerParameterFamilies.SumParameterFiniteComponent) (hRC : ArtinGalois.CharacterMultiplicity.ResChars)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (k L K : DworkFamily.St.Fld) [NumberField k] [NumberField K] [NumberField L] (h1 : k ≤ K) (h2 : K ≤ L)
    (hfin : FiniteDimensional ℚ L) (hgal : letI := ArtinGalois.alg (h1.trans h2); IsGalois k L)
    (τ : RamanujanSelberg.RealIsobaricSum k) (hτ : IsSum τ) (SK : RamanujanSelberg.RealIsobaricSum K) (hSK : IsSum SK)
    (hAE : letI := ArtinGalois.alg h1; EqAtAlmostAllPlaces (isobaricSumDatum SK) (res K (isobaricSumDatum τ))) (hlay : ArtinGalois.BrauerParameterFamilies.Layers k L τ)
    (u' : RamanujanSelberg.Pl K) (u : RamanujanSelberg.Pl k) (hunr : ArtinGalois.BrauerParameterFamilies.UnrIn k L (h1.trans h2) u)
    (φ : Fam k) (hφ : OfSum r τ φ) (χ : Fin φ.n → LocalCorrespondence.WD (lf u) 1) (hχ : LocalCorrespondence.WD.IsSum χ 0 (φ.fin u))
    (hMk : ArtinGalois.CharacterMultiplicity.MultOf r k L τ u (φ.fin u)) (j : LocalCorrespondence.Ext (lf u) (lf u'))
    (hu' : letI := ArtinGalois.alg h1; u'.asIdeal.under (𝓞 k) = u.asIdeal) (hj : letI := ArtinGalois.alg h1; j.Over) :
    ∃ V' : LocalCorrespondence.WD (lf u') φ.n, LocalCorrespondence.WD.IsRes j (φ.fin u) V' ∧ IsobaricHasFiniteParameter r u' SK V' := by
  letI := ArtinGalois.alg h1
  have hunrK := unrIn_top h1 h2 hu' hunr
  have hpl : u'.under (𝓞 k) = u := IsDedekindDomain.HeightOneSpectrum.ext hu'
  subst hpl
  obtain ⟨ψ, hψ⟩ := (hM.comp a ε r hL K SK hSK.2).1
  obtain ⟨θ, hθ⟩ := ((hO.1 a ε r hL k K).1 φ φ).2.2.2.2
  have hkeep := (hO.2.1 a ε r hL k K).2.1 φ θ hθ
  have hsφ : Small φ := hT.small a ε r hL k τ φ hτ hφ
  have hsθ : Small θ := hkeep.1 hsφ
  have hdφ : HasDat φ (isobaricSumDatum τ) := ((hM.comp a ε r hL k τ hτ.2).2 φ hφ).2.1
  have hdψ : HasDat ψ (isobaricSumDatum SK) := ((hM.comp a ε r hL K SK hSK.2).2 ψ hψ).2.1
  have hψn : ψ.n = θ.n := ArtinGaloisProofs.e_e51.n_eq_of_dat hM ψ θ _ _ hdψ (hkeep.2.2.2 _ hdφ) hAE
  have hsψ : Small ψ := hT.small a ε r hL K SK ψ hSK hψ
  have hSDψ := (hSD a ε r hL K SK ψ hSK.2 hψ u').1
  obtain ⟨hθn, hθres, -⟩ := hθ
  have hRes0 := hθres u' j hj
  clear hθres hkeep hdψ
  cases θ with
  | mk nθ finθ reθ coθ dimRθ dimCθ unrθ =>
  cases ψ with
  | mk nψ finψ reψ coψ dimRψ dimCψ unrψ =>
  simp only at hθn hψn hRes0 hsθ hsψ hSDψ
  subst hθn
  subst hψn
  have hRes : LocalCorrespondence.WD.IsRes j (φ.fin _) (finθ u') := hRes0
  have hMK : ArtinGalois.CharacterMultiplicity.MultOf r K L SK u' (finθ u') := by
    intro M _ hM hl SM hSM hae ψM hψM w e hw he U hU
    have hw' : (letI := ArtinGalois.alg (h1.trans hM); w.asIdeal.under (𝓞 k) = (u'.under (𝓞 k)).asIdeal) := by
      letI := ArtinGalois.alg hM; letI := ArtinGalois.alg (h1.trans hM)
      show _ = Ideal.under (𝓞 k) u'.asIdeal
      rw [← hw]
      exact Ideal.ext fun _ => Iff.rfl
    have hUk := isRes_comp hIS j e hRes hU
    obtain ⟨hn, hk⟩ := hMk M (h1.trans hM) ⟨h1.trans hM, hl.2.1, hl.2.2⟩ SM hSM (ae_down h1 hM hAE hae) ψM hψM w
      (extComp j e) hw' (extComp_over h1 hM j e hj he) U hUk
    exact ⟨hn, fun _ μ' _ _ => mult_all (extComp j e) (fun g'' => hIS _ _ _ g'') χ (φ.fin _) hχ U _ hUk hk μ'⟩
  have hmult := hBC a ε r hL K L h2 hfin (galois_top h1 h2 hgal) SK hSK (layers_top h1 hlay hAE) u' hunrK
    ⟨φ.n, finψ, reψ, coψ, dimRψ, dimCψ, unrψ⟩ hψ (finθ u') hMK
  obtain ⟨χ', hχ'⟩ := hRC _ _ j φ.n χ (φ.fin _) (finθ u') hχ hRes
  have hiso : (finθ u').Iso (finψ u') := hLF (lf u') ((hT.llc.2.1.1 (lf u')).2.2) φ.n χ' (finθ u') (finψ u') hχ'
    (hsθ.1 u') (hsψ.1 u') (fun μ hμ => (hmult μ hμ).symm)
  exact ⟨finψ u', isRes_iso_right hRes hiso, hSDψ⟩

theorem parameterLemmaOfMultiplicities_holds : ArtinGalois.CharacterMultiplicity.ParameterLemmaOfMultiplicities := by
  unfold ArtinGalois.CharacterMultiplicity.ParameterLemmaOfMultiplicities ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
  intro hT hM hO hBC hLM hLF hIS hSD _hRM hRC k L K _ _ _ h1 h2 hfin hgal τ hτ SK hSK hAE hlay a ε r hL u m V hunr
    hV hχV
  obtain ⟨φ, hφ⟩ := (hM.comp a ε r hL k τ hτ.2).1
  obtain ⟨hm, hiso⟩ := (hSD a ε r hL k τ φ hτ.2 hφ u).2 m V hV
  subst hm
  obtain ⟨χ, hχ⟩ := hχV
  have hχ' : LocalCorrespondence.WD.IsSum χ 0 (φ.fin u) := isSum_iso hχ (iso_symm hiso)
  have hMk := multiplicity_layers_eq_restrict_parameter hT hM hBC hLM hLF hL k L (h1.trans h2) hfin hgal τ hτ hlay u hunr φ hφ ⟨χ, hχ'⟩
  intro u' j hu' hj
  obtain ⟨V', hV'1, hV'2⟩ := multiplicity_descent_to_subfield hT hM hO hBC hLF hIS hSD hRC hL k L K h1 h2 hfin hgal τ hτ SK hSK hAE hlay u' u
    hunr φ hφ χ hχ' hMk j hu' hj
  exact ⟨V', isRes_iso_left hiso hV'1, hV'2⟩

end ArtinGaloisProofs.LocalParameterComposite
