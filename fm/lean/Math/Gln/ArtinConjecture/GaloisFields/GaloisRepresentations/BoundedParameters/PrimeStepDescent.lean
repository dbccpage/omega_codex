import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.BoundednessAlongTowers
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.locBdJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.BoundedStepLemmas
open DworkFamily.St (Fld Qb)

theorem step {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hSB : StepBd) (hSE : StepEx)
    (hComp : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) {F F' : Fld} [NumberField F] [NumberField F'] (h : F ≤ F') [IsTotallyComplex F]
    (hg : letI := ArtinGalois.alg h; IsGalois F F') (hp : letI := ArtinGalois.alg h; (Module.finrank F F').Prime) (B : RamanujanSelberg.RealIsobaricSum F) (hB : IsSum B) :
    letI := ArtinGalois.alg h; ∃ B' : RamanujanSelberg.RealIsobaricSum F', IsSum B' ∧ EqAtAlmostAllPlaces (isobaricSumDatum B') (res F' (isobaricSumDatum B)) ∧
      ∀ φ : Fam F, OfSum r B φ → ∀ w : RamanujanSelberg.Pl F,
        (∀ φ' : Fam F', OfSum r B' φ' → ∀ w' : RamanujanSelberg.Pl F', w'.under (𝓞 F) = w → HasBoundedWeilImage (φ'.fin w')) → HasBoundedWeilImage (φ.fin w) := by
  letI := ArtinGalois.alg h
  obtain ⟨B', hB', hae⟩ := hSE F F' ‹IsTotallyComplex F› hg hp B hB
  refine ⟨B', hB', hae, fun φ hφ w hw => ?_⟩
  obtain ⟨φ', hφ'⟩ := (hComp a ε r hL F' B' hB'.2).1
  obtain ⟨w', rfl⟩ := over_ex h w
  exact (hSB a ε r hL F F' ‹IsTotallyComplex F› hg hp B B' φ φ' hB hB' hae hφ hφ' w').2 (hw φ' hφ' w' rfl)

def DescentProperty {k K : Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) (SK : RamanujanSelberg.RealIsobaricSum K) (Q : RamanujanSelberg.Pl k → Prop)
    (r : LocalCorrespondence.Rec) (F : Fld) : Prop :=
  ∀ (hKF : K ≤ F) [NumberField F] (B : RamanujanSelberg.RealIsobaricSum F), IsSum B → (letI := ArtinGalois.alg hKF; EqAtAlmostAllPlaces (isobaricSumDatum B) (res F (isobaricSumDatum SK))) →
    ∀ φ : Fam F, OfSum r B φ → ∀ w : RamanujanSelberg.Pl F, (letI := ArtinGalois.alg (hkK.trans hKF); Q (w.under (𝓞 k))) → HasBoundedWeilImage (φ.fin w)

theorem descend {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hSB : StepBd) (hSE : StepEx)
    (hComp : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) {k K K'' : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField K'']
    (hkK : k ≤ K) (hK : K ≤ K'') (ht : letI := ArtinGalois.alg hK; SolubleTowers.IsTower K K'') (SK : RamanujanSelberg.RealIsobaricSum K) (Q : RamanujanSelberg.Pl k → Prop)
    (htop : DescentProperty hkK SK Q r K'') : DescentProperty hkK SK Q r K := by
  refine chain hK (DescentProperty hkK SK Q r) htop (fun F F' hKF h hF' hst hD => ?_) ht
  intro hKF' _ B hB hae φ hφ w hw
  haveI : NumberField F' := nf_of_le hF'
  haveI : IsTotallyComplex F := by
    letI : Algebra k F := ArtinGalois.alg (hkK.trans hKF')
    exact NumberField.isTotallyComplex_of_algebra (F := k) F
  obtain ⟨B', hB', hae', hdesc⟩ := step hL hSB hSE hComp h hst.1 hst.2 B hB
  refine hdesc φ hφ w fun φ' hφ' w' hw' => hD (hKF'.trans h) B' hB' ?_ φ' hφ' w' ?_
  · letI := ArtinGalois.alg h
    have h1 := ArtinGaloisProofs.DegreeOneTowerBaseChange.ae_res (K := F') hae
    rw [res_res' hKF' h] at h1
    exact ae_tr hae' h1
  · have hu := under_under (hkK.trans hKF') h w'
    letI := ArtinGalois.alg (hkK.trans (hKF'.trans h))
    rw [← hu, hw']
    exact hw

end ArtinGaloisProofs.locBdJ
