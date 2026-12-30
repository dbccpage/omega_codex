import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.TotalVariation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.UnitarySumParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.LocalParameterMatching
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureTransport
open DworkFamily.St

variable {k : Fld} [NumberField k]

theorem satAt_eq_of_near (f g : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (hg : ArtinGalois.Aut.Sph g.φ) (hN : ArtinGalois.Pair.Near f g)
    (w : RamanujanSelberg.Pl k) (a b : Multiset ℂ) (ha : ArtinGalois.Fam.SatAt w f.φ a) (hb : ArtinGalois.Fam.SatAt w g.φ b) : a = b := by
  have H := ArtinGaloisProofs.sameFam.near_sat f g hf hg hN
  have hn : g.n = f.n := ArtinGaloisProofs.sameFam.near_n f g hf hg hN
  obtain ⟨n, hp, φ, hc⟩ := f
  obtain ⟨m, hp', φ', hc'⟩ := g
  dsimp only at hn ha hb H hf hg
  subst hn
  have hcu : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ := ⟨hc, hf⟩
  have hcu' : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ' := ⟨hc', hg⟩
  have hSm : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 → ArtinGalois.Fam.IsAlmostSphericalCuspForm ψ := fun ψ hψ h0 =>
    (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds k m φ hp hcu ψ hψ h0).1
  have hSm' : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ', ψ ≠ 0 → ArtinGalois.Fam.IsAlmostSphericalCuspForm ψ := fun ψ hψ h0 =>
    (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds k m φ' hp' hcu' ψ hψ h0).1
  obtain ⟨π, -, hL⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin m), π.Unitary ∧ RamanujanSelberg.Link φ π := RamanujanSelberg.down k ⟨m, hp, φ, hc⟩
  obtain ⟨π', -, hL'⟩ : ∃ π' : AutomorphicRepresentationsGL.Cusp k (Fin m), π'.Unitary ∧ RamanujanSelberg.Link φ' π' := RamanujanSelberg.down k ⟨m, hp', φ', hc'⟩
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π u = RamanujanSelberg.satR π' u := by
    filter_upwards [H] with u ⟨c, h1, h2⟩
    exact ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k m φ π u hL).1 c h1).2.trans
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k m φ' π' u hL').1 c h2).2.symm
  have sm := RamanujanSelberg.strongMultiplicityOneSatake_holds k m π π' hp hsat w
  have e1 := (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd hp hcu hSm π hL w a ha).2
  have e2 := (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd hp hcu' hSm' π' hL' w b hb).2
  exact e1.symm.trans (sm.2.2.trans e2)

theorem isobaricSatakeParameter_eq {S S' : RamanujanSelberg.RealIsobaricSum k} (hS : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ) (hS' : ∀ i, ArtinGalois.Aut.Sph (S'.f i).φ)
    (hA : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum S) (ArtinGalois.Pair.isobaricSumDatum S')) {v : RamanujanSelberg.Pl k} {a a' : Multiset ℂ}
    (ha : ArtinGalois.Aut.IsobaricHasSatakeParameter S v a) (ha' : ArtinGalois.Aut.IsobaricHasSatakeParameter S' v a') : a = a' := by
  obtain ⟨e, he⟩ := ArtinGaloisProofs.RealExponentMultiplicityOne.strong_multiplicity_one_isobaric S S' hS hS' hA
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := ha'
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(he i).1, satAt_eq_of_near (S.f i) (S'.f (e i)) (hS i) (hS' (e i)) (he i).2 v (b i) (b' (e i)) (hb i) (hb' (e i))]

theorem datum_eq_of_eq_off_finset {Sg T : Finset (RamanujanSelberg.Pl k)} {r : ℕ} {S S' : RamanujanSelberg.RealIsobaricSum k} {x x' : ArtinGalois.Pair.Dat k}
    (hx : ArtinGalois.AdelicMeasuresSpectralDensities.IsDatumOfIsobaricSum Sg r S x) (hx' : ArtinGalois.AdelicMeasuresSpectralDensities.IsDatumOfIsobaricSum Sg r S' x') (h : ∀ v ∉ T, x v = x' v) : x = x' := by
  have hS := hx.1.2
  have hS' := hx'.1.2
  have hA : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum S) (ArtinGalois.Pair.isobaricSumDatum S') := by
    have hc : ∀ᶠ v in cofinite, v ∉ Sg ∪ T := (Sg ∪ T).finite_toSet.compl_mem_cofinite
    filter_upwards [hc, eventually_all.2 hS, eventually_all.2 hS'] with v hv hs hs' m hm
    have hvS : v ∉ Sg := fun e => hv (Finset.mem_union_left _ e)
    have hvT : v ∉ T := fun e => hv (Finset.mem_union_right _ e)
    obtain ⟨a, ha, hxa⟩ := hx.2.2.2 v hvS
    obtain ⟨a', ha', hxa'⟩ := hx'.2.2.2 v hvS
    rw [← ArtinGaloisProofs.RealExponentMultiplicityOne.ps_tot, ← ArtinGaloisProofs.RealExponentMultiplicityOne.ps_tot, ← (ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.sumSatake_iff_eq_total S hS hs a).1 ha,
      ← (ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.sumSatake_iff_eq_total S' hS' hs' a').1 ha', ← hxa, ← hxa', h v hvT]
  funext v
  by_cases hv : v ∈ Sg
  · rw [hx.2.2.1 v hv, hx'.2.2.1 v hv]
  · obtain ⟨a, ha, hxa⟩ := hx.2.2.2 v hv
    obtain ⟨a', ha', hxa'⟩ := hx'.2.2.2 v hv
    funext m
    rw [hxa, hxa', isobaricSatakeParameter_eq hS hS' hA ha ha']

end ArtinGaloisProofs.SpectralMeasureTransport
