import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.SatakeUniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.spgam
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

theorem main {B : Base} (D : Datum B) (φ : RamanujanSelberg.G D.K D.N → ℂ) (hSph : Sph φ) (hcusp : RamanujanSelberg.IsCuspForm φ)
    (hInv : IsInv (D := D) φ) (hU : SatakeParametersAlmostUnique φ) (hMv : MvFn) (hAd : AdPerm) (hHo : AdHomeo) (hSat : SatMv)
    (hCu : CuspMv) (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K) (Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D)
    (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K) (hGal : GalK D g) (hA : IsGamA D g gK Ah a) :
    ∀ χ ∈ SatakeSpan φ, (fun x => χ (AhA D g a x)) ∈ SatakeSpan φ := by
  obtain ⟨hex, _, hinj⟩ := hMv D g hGal
  choose π hπ hπq using hex
  have hπi : Function.Injective π := fun u v h => hinj u v (π u) (hπ u) (h ▸ hπ v)
  have hφS : φ ∈ SatakeSpan φ := Submodule.subset_span ⟨hSph, hcusp, Filter.Eventually.of_forall fun _ _ h => h⟩
  intro χ hχ
  induction hχ using Submodule.span_induction with
  | mem χ hχS =>
    obtain ⟨-, hχc, hev⟩ := hχS
    refine Submodule.subset_span ⟨hSph, hCu D g gK Ah a hGal hA (hHo D g gK Ah a hGal hA) χ hχc, ?_⟩
    have h2 := hπi.tendsto_cofinite.eventually hev
    have h3 := hπi.tendsto_cofinite.eventually hSph
    have h4 := hπi.tendsto_cofinite.eventually hU
    filter_upwards [hInv g hGal, h2, h3, h4] with u hI h2 h3 h4
    intro b hb
    obtain ⟨ψ', hψ'S, hψ'0, hψ'⟩ := hI (π u) b (hπ u) ⟨φ, hφS, hcusp.ne, hb⟩
    obtain ⟨c, hc⟩ := h3
    have hbc := h4 ψ' hψ'S hψ'0 _ c hψ' hc
    rw [← hbc] at hc
    have hχs := h2 _ hc
    have := hSat D g gK Ah a hGal hA u (π u) (hAd D g gK Ah a hGal hA u (π u) (hπ u)) (hπq u).symm χ _ hχs
    by_cases hg : g ∈ DworkFamily.St.Gal B.E
    · simpa [hg] using this
    · simpa [hg, Multiset.map_map, Function.comp_def] using this
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

end ArtinGaloisProofs.spgam

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
theorem cuspSpaceStableOfTransport_holds : ArtinGalois.HarmonicFormComparison.CuspSpaceStableOfTransport := by
  unfold ArtinGalois.HarmonicFormComparison.CuspSpaceStableOfTransport
  intro hMv hAd hHo hSat hCu
  unfold ArtinGalois.HarmonicFormComparison.CuspSpaceGaloisStableSatake
  intro B D U V _ _ σ f hn hSph hInv hU g α Ah J ψ hG gK a hA
  have aux : ∀ (m : ℕ) (h : m = D.N) (φ0 : RamanujanSelberg.G D.K m → ℂ), Sph φ0 → RamanujanSelberg.IsCuspForm φ0 →
      Sph (h ▸ φ0) ∧ RamanujanSelberg.IsCuspForm (h ▸ φ0) := by
    intro m h; subst h; exact fun _ a b => ⟨a, b⟩
  obtain ⟨h1, h2⟩ := aux f.n hn f.φ hSph f.cusp
  exact ArtinGaloisProofs.spgam.main D _ h1 h2 hInv hU hMv hAd hHo hSat hCu g gK Ah a hG.1.1 hA
end ArtinGalois.HarmonicFormComparison
