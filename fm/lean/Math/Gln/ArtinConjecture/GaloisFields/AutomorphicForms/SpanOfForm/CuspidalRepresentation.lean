import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.SatakeOfFiniteVector
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.FormToCuspidalRepresentation
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem mem_cuspidal_of_mem_spanOfForm (e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e) (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp K (Fin n))
    (hU : π.Unitary) (φ : RamanujanSelberg.G K n → ℂ) (hφ : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (RamanujanSelberg.satR π v)) :
    ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, (fun g => ψ (e.symm g)) ∈ π.1 := by
  intro ψ hψ
  let L : (RamanujanSelberg.G K n → ℂ) →ₗ[ℂ] (RamanujanSelberg.GK K n → ℂ) := LinearMap.funLeft ℂ ℂ e.symm
  have hle : ArtinGalois.Aut.SatakeSpan φ ≤ π.1.comap L := by
    refine Submodule.span_le.2 ?_
    rintro χ ⟨-, hc, hs⟩
    show (fun g => χ (e.symm g)) ∈ π.1
    exact CyclicBaseChange.V.mem K n π χ e hn hU he hc (by filter_upwards [hφ, hs] with v h1 h2 using h2 _ h1)
  exact hle hψ

theorem mem_spanOfForm_of_mem_finiteVectors (e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e) (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp K (Fin n))
    (hU : π.Unitary) (φ : RamanujanSelberg.G K n → ℂ) (hsph : ArtinGalois.Aut.Sph φ)
    (hφ : ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ a → a = RamanujanSelberg.satR π v) :
    ∀ ψ ∈ π.fin, (fun g => ψ (e g)) ∈ ArtinGalois.Aut.SatakeSpan φ := by
  intro ψ hψ
  by_cases h0 : ψ = 0
  · subst h0
    exact Submodule.zero_mem _
  · refine Submodule.subset_span ⟨hsph, RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom K n e ψ he (RamanujanSelberg.bdd K n π hn hU ψ hψ h0), ?_⟩
    filter_upwards [hφ, sat_fin e he π hψ] with v h1 h2 a ha
    rw [h1 a ha]
    exact h2

end ArtinGaloisProofs.FormToCuspidalRepresentation

theorem ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds : ArtinGalois.AutomorphyLiftingGlobalData.ToCusp := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.ToCusp
  intro k _ _ n e hn he
  refine ⟨fun φ hc hs => ?_, fun π hU ψ hψ h0 => ?_⟩
  · obtain ⟨π, hU, hL⟩ := RamanujanSelberg.down k ⟨n, hn, φ, hc⟩
    have hloc : ∀ v a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.satR π v = a := fun v a h =>
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n φ π v hL).1 a h).2
    refine ⟨π, hU, ArtinGaloisProofs.FormToCuspidalRepresentation.mem_cuspidal_of_mem_spanOfForm e he hn π hU φ ?_, ArtinGaloisProofs.FormToCuspidalRepresentation.mem_spanOfForm_of_mem_finiteVectors e he hn π hU φ hs ?_⟩
    · filter_upwards [hs] with v ⟨a, ha⟩
      rw [hloc v a ha]
      exact ha
    · exact Eventually.of_forall fun v a ha => (hloc v a ha).symm
  · have hsat := ArtinGaloisProofs.FormToCuspidalRepresentation.sat_fin e he π hψ
    have hc := RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom k n e ψ he (RamanujanSelberg.bdd k n π hn hU ψ hψ h0)
    have hsph : ArtinGalois.Aut.Sph (fun g => ψ (e g)) := hsat.mono fun v h => ⟨_, h⟩
    refine ⟨hc, hsph, ArtinGaloisProofs.FormToCuspidalRepresentation.mem_cuspidal_of_mem_spanOfForm e he hn π hU _ hsat,
      ArtinGaloisProofs.FormToCuspidalRepresentation.mem_spanOfForm_of_mem_finiteVectors e he hn π hU _ hsph ?_⟩
    filter_upwards [hsat] with v h a ha
    exact ArtinGaloisProofs.FormToCuspidalRepresentation.sat_uniq hc.ne ha h
