import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.PlaceAbove
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeValueField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

variable [CanP]

theorem family_hecke_limit_clauses (hFIn : ArtinGalois.ReciprocityTheoremAssembly.FIn) {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) :
    (∀ χ x a, 𝓕.Cl χ x → ‖x a‖ ≤ 1) ∧
    (∀ χ x Fs w, 𝓕.Appr χ x Fs → Off D w → ∃ a : ℕ → Multiset ℂ, (∀ᶠ n in NatHyperfilter₂, SatAt (w n) (Fs n) (a n)) ∧
      PolynomialTendsto (fun n => hp B (a n)) ((𝓕.FamilyHeckePolynomial w).map x)) := by
  obtain ⟨H, C, rfl, h0, -⟩ := hFIn.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  have hA := (hFIn.familyThroughAnchorTheorems₂ B D c H C 𝓕.can h0).2 φ0 𝓕
  exact ⟨fun χ x a h => (hA.2.2.2.2.2.2.2.2.2.2.1 χ x a h).1, hA.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem sat_link (hFIn : ArtinGalois.ReciprocityTheoremAssembly.FIn) {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') (hS0 : D'.S0p) {c : Coef B}
    {𝔊 : Loci D' c} {φ0 : RamanujanSelberg.G D'.K D'.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {χ' : Arith D'} {x' : 𝓕.TT →+* Ql B.p}
    {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (hA : 𝓕.Appr χ' x' fun _ => φ') {φ : RamanujanSelberg.G D.K D.N → ℂ} (hbc : IsCuspidalBaseChange₃ φ φ')
    {w : RamanujanSelberg.Pl D.K} (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal) {a : Multiset ℂ} (ha : SatAt w φ a) :
    ∃ (w' : RamanujanSelberg.Pl D'.K) (f : ℕ), 0 < f ∧ f ≤ Module.finrank ℚ D'.K ∧ (B.p : 𝓞 D'.K) ∉ w'.asIdeal ∧
      Off D' (fun _ => w') ∧ ∀ j, x' ((𝓕.FamilyHeckePolynomial fun _ => w').coeff j) = (hp B (a.map (· ^ f))).coeff j := by
  have hK := reach_le' L.reach
  have := isTotallyComplex_K₂ D
  obtain ⟨w', f, hod, hf, hfb, hp', hoff⟩ := above hK hS0 w hw
  refine ⟨w', f, hf, hfb, hp', hoff, fun j => ?_⟩
  have hT := ArtinGalois.Fam.towerImplication_holds hFIn.ins
  have hn : 0 < D.N := by have := B.h7; show 0 < B.p; omega
  have hs := (hT B D.K D'.K D.N hn L.reach φ φ' hbc).1 w' w f a hod ha
  obtain ⟨s, hs1, hs2⟩ := (family_hecke_limit_clauses hFIn 𝓕).2 χ' x' _ _ hA hoff
  have hcu : IsAlmostSphericalCuspForm φ' := ⟨hbc.2.1, hbc.2.2.2.1⟩
  have hev : ∀ᶠ n in NatHyperfilter₂, (hp B (s n)).coeff j = (hp B (a.map (· ^ f))).coeff j := by
    filter_upwards [hs1] with n hn'
    rw [ArtinGaloisProofs.CyclicTowerPrimeRefinement.satAt_uniq hFIn.ins.smo hFIn.ins.llc hn hcu hn' hs]
  have h1 := hs2 j
  rw [Polynomial.coeff_map] at h1
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (hev.mono fun n hn' => hn'.symm))

end ArtinGaloisProofs.SatakeValueField
