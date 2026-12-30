import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.FrobeniusEigenvalues
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.Restriction
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.BaseChangeExactness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem exact_at {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hLLC : LocalCorrespondence.LLC) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar)
    (hA12 : ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma) (hD : ArtinGalois.BrauerParameterFamilies.SumParameterFiniteComponent)
    {k' L K : DworkFamily.St.Fld} [NumberField k'] [NumberField K] [NumberField L] (h1 : k' ≤ K) (h2 : K ≤ L)
    (hfin : FiniteDimensional ℚ L) (hgal : letI := ArtinGalois.alg (h1.trans h2); IsGalois k' L)
    (τ : RamanujanSelberg.RealIsobaricSum k') (hτ : IsSum τ) (φτ : Fam k') (hφτ : OfSum r τ φτ)
    (SK : RamanujanSelberg.RealIsobaricSum K) (hSK : IsSum SK) (ψ : Fam K) (hψ : OfSum r SK ψ) (θ : Fin SK.r → Fam K)
    (hθ : ∀ i, OfForm r (SK.f i) (θ i))
    (hsum : ∀ v, WD.IsSum (fun i => (θ i).fin v) (fun i => (SK.x i : ℂ)) (ψ.fin v))
    (hgood : ∀ i v, ((θ i).fin v).Unr → ∃ c, RamanujanSelberg.Sat v (SK.f i).φ c)
    (hAE : letI := ArtinGalois.alg h1; EqAtAlmostAllPlaces (isobaricSumDatum SK) (res K (isobaricSumDatum τ)))
    (hLay : ∀ (M : DworkFamily.St.Fld) [NumberField M] (hM : k' ≤ M), ArtinGalois.FieldTowers.ALayer k' L M →
      ∃ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM ∧ letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum τ)))
    (u : RamanujanSelberg.Pl k') (hu : ArtinGalois.BrauerParameterFamilies.UnrIn k' L (h1.trans h2) u) (hV : (φτ.fin u).Unr)
    (w : RamanujanSelberg.Pl K) (hw : letI := ArtinGalois.alg h1; w.under (𝓞 k') = u) (Φ : (lf u).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    letI := ArtinGalois.alg h1; SK.HasIsobaricSatakeParameters w (((φτ.fin u).ρ Φ).charpoly.roots.map (· ^ w.asIdeal.inertiaDeg (𝓞 k'))) := by
  letI := ArtinGalois.alg h1
  obtain ⟨z, hz⟩ := ArtinGaloisProofs.QuadraticDescentOffP.sum_of_unr hLLC (φτ.fin u) hV
  have hsp := (hD a ε r hL k' τ φτ hτ.2 hφτ u).1
  obtain ⟨e, he⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.exists_local_ext_over (F := k') (K := K) hw
  have hw' : w.asIdeal.under (𝓞 k') = u.asIdeal := by rw [← hw]; rfl
  obtain ⟨V', hres, hsp'⟩ := hA12 k' L K h1 h2 hfin hgal τ hτ SK hSK hAE hLay a ε r hL u φτ.n (φτ.fin u) hu hsp
    ⟨fun i => ArtinGaloisProofs.QuadraticDescentOffP.uW (z i), hz⟩ w e hw' he
  have hV' : V'.Unr := unr_res hLLC e hres hV
  obtain ⟨hn, hiso⟩ := (hD a ε r hL K SK ψ hSK.2 hψ w).2 _ V' hsp'
  obtain ⟨hu1, hu2⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.iso_roots hiso hV'
  have hψu : (ψ.fin w).Unr := cast_unr hn _ hu1
  obtain ⟨Φw, hΦw⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob (lf w)
  have hq := (ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_v hw he).2
  have hr := ArtinGaloisProofs.CyclicAdmissibilityWeights.roots_res e (φτ.fin u) V' hres hV hq Φ hΦ Φw hΦw
  have hs := sat_of_unr hL hNP SK hSK.1 θ ψ hθ hsum hgood w hψu Φw hΦw
  rw [← cast_roots hn (ψ.fin w) Φw, hu2 Φw, hr] at hs
  exact hs

end ArtinGaloisProofs.BaseChangeExactness
