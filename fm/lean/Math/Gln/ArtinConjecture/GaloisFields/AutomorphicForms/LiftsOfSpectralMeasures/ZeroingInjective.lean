import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LiftsOfSpectralMeasures.MeasureTransport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.UnitarySumParameters
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralLiftPlaceIndependence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis (zeroCoordsAtPlaces)

variable {k : Fld} [NumberField k] [IsCMField k]

theorem space_eq_of_eventually_satake_iff {n : ℕ} {φ ψ : RamanujanSelberg.G k n → ℂ} (hφ : Sph φ) (hψ : Sph ψ)
    (H : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a ↔ RamanujanSelberg.Sat u ψ a) : SatakeSpan φ = SatakeSpan ψ := by
  unfold SatakeSpan; congr 1; ext χ; simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, hc, he⟩; exact ⟨hψ, hc, (he.and H).mono fun u h a ha => h.1 a ((h.2 a).2 ha)⟩
  · rintro ⟨_, hc, he⟩; exact ⟨hφ, hc, (he.and H).mono fun u h a ha => h.1 a ((h.2 a).1 ha)⟩

theorem satAt_form (f g : RamanujanSelberg.Form k) (hn : f.n = g.n) (hf : Sph f.φ) (hg : Sph g.φ)
    (H : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u f.φ a ↔ RamanujanSelberg.Sat u g.φ a) {v : RamanujanSelberg.Pl k} {b : Multiset ℂ}
    (hb : ArtinGalois.Fam.SatAt v g.φ b) : ArtinGalois.Fam.SatAt v f.φ b := by
  obtain ⟨n, pos, φ, cu⟩ := f
  obtain ⟨n', pos', ψ, cu'⟩ := g
  simp only at hn; subst hn
  unfold ArtinGalois.Fam.SatAt at hb ⊢
  rwa [space_eq_of_eventually_satake_iff hf hg H]

theorem satAt_uniq (f : RamanujanSelberg.Form k) (hf : Sph f.φ) {v : RamanujanSelberg.Pl k} {b b' : Multiset ℂ}
    (hb : ArtinGalois.Fam.SatAt v f.φ b) (hb' : ArtinGalois.Fam.SatAt v f.φ b') : b = b' := by
  have hcu : ArtinGalois.Fam.IsAlmostSphericalCuspForm f.φ := ⟨f.cusp, hf⟩
  have hSm : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ, ψ ≠ 0 → ArtinGalois.Fam.IsAlmostSphericalCuspForm ψ := fun ψ hψ h0 =>
    (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds k f.n f.φ f.pos hcu ψ hψ h0).1
  obtain ⟨π, -, hLk⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin f.n), π.Unitary ∧ RamanujanSelberg.Link f.φ π :=
    RamanujanSelberg.down k (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.mkF f.pos f.φ f.cusp)
  exact (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd f.pos hcu hSm π hLk v b hb).2.symm.trans
    (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd f.pos hcu hSm π hLk v b' hb').2

theorem zeroCoordsAtPlaces_injOn (tr : Tree) {Sg Sg₂ : Finset (RamanujanSelberg.Pl k)} (h : Sg ⊆ Sg₂) (r : ℕ) :
    Set.InjOn (zeroCoordsAtPlaces Sg₂) {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x} := by
  rintro x ⟨S, hx⟩ x' ⟨S', hx'⟩ hzz
  obtain ⟨⟨hU, hSph⟩, hr, h0, hs⟩ := hx
  obtain ⟨⟨hU', hSph'⟩, hr', h0', hs'⟩ := hx'
  have hcof : ∀ᶠ v in cofinite, v ∉ Sg₂ ∧ (∀ i, ∃ a, RamanujanSelberg.Sat v (S.f i).φ a) ∧ ∀ i, ∃ a, RamanujanSelberg.Sat v (S'.f i).φ a :=
    (Sg₂.eventually_cofinite_notMem).and ((eventually_all.2 hSph).and (eventually_all.2 hSph'))
  have H : ∀ᶠ v in cofinite, ∀ a, IsobaricHasSatakeParameter S v a ↔ IsobaricHasSatakeParameter S' v a := by
    filter_upwards [hcof] with v hv3 a
    obtain ⟨hv, h1, h2⟩ := hv3
    have hvs : v ∉ Sg := fun h' => hv (h h')
    obtain ⟨a0, ha0, hx0⟩ := hs v hvs
    obtain ⟨a1, ha1, hx1⟩ := hs' v hvs
    have e0 : a0 = ArtinGaloisProofs.RealExponentMultiplicityOne.tot S v := (ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.sumSatake_iff_eq_total S hSph h1 a0).1 ha0
    have e1 : a1 = ArtinGaloisProofs.RealExponentMultiplicityOne.tot S' v := (ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.sumSatake_iff_eq_total S' hSph' h2 a1).1 ha1
    have hxv : x v = x' v := by have := congrFun hzz v; simpa [zeroCoordsAtPlaces, hv] using this
    have et : ArtinGaloisProofs.RealExponentMultiplicityOne.tot S v = ArtinGaloisProofs.RealExponentMultiplicityOne.tot S' v := by
      refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.RealExponentMultiplicityOne.zero_tot S v h1) (ArtinGaloisProofs.RealExponentMultiplicityOne.zero_tot S' v h2) fun m _ => ?_
      rw [← e0, ← e1, ← hx0 m, ← hx1 m, hxv]
    rw [ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.sumSatake_iff_eq_total S hSph h1, ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.sumSatake_iff_eq_total S' hSph' h2, et]
  obtain ⟨e, he⟩ := ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.main S S' hSph hSph' H
  funext v
  by_cases hv2 : v ∈ Sg₂
  · by_cases hv : v ∈ Sg
    · rw [h0 v hv, h0' v hv]
    · obtain ⟨a, ha, hxa⟩ := hs v hv
      obtain ⟨a', ha', hxa'⟩ := hs' v hv
      obtain ⟨b, hb, rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := ha'
      have hbb : ∀ i, b i = b' (e i) := fun i => satAt_uniq (S.f i) (hSph i) (hb i)
        (satAt_form (S.f i) (S'.f (e i)) (he i).1 (hSph i) (hSph' (e i)) (he i).2.2 (hb' (e i)))
      funext m
      rw [hxa m, hxa' m]
      congr 1
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp e _)
      rw [hbb i, hU i, hU' (e i)]
  · have := congrFun hzz v; simpa [zeroCoordsAtPlaces, hv2] using this

end ArtinGaloisProofs.SpectralLiftPlaceIndependence
