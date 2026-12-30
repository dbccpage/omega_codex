import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.Approximants
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam ArtinGalois.Fam.F9_one

set_option maxHeartbeats 800000 in
theorem pt_prime [CanP] (hI : AutomorphicInputs) (hS : WeightRingProperties) (hTow : BaseChangeTowerProperties) {B : Base} {D D' : Datum B} {c : Coef B}
    (L : DatumLiesOver D D') (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥)
    (τ : ∀ n, AbstractLevelHeckeAlgebra (D'.lv nn hnn) c n →+* AbstractLevelHeckeAlgebra D c n) (τT : bT (D'.lv nn hnn) c →+* bT D c)
    (hτ : ∀ t n, (τT t).at n = τ n (t.at n))
    (hev : ∀ᶠ n in NatHyperfilter₂, ∀ (χ : Arith D) (χ' : Arith (D'.lv nn hnn)) (φ : RamanujanSelberg.G D.K D.N → ℂ)
        (φ' : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p), χ.Lev n →
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ ((lvL L nn hnn).ν g).1 * χ.δ ((lvL L nn hnn).ν g).2) →
        (∀ (w' : PlaceOutsideLevel (D'.lv nn hnn) n) (w : PlaceOutsideLevel D n) e a', LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 φ' a' →
          ∃ a, SatAt w.1 φ a ∧ a' = a.map (· ^ e)) →
        EvF n χ φ f → EvF n χ' φ' (f.comp (τ n)))
    {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (𝓕' : FamilyThroughAnchor 𝔊' φ0') (hBC : IsCuspidalBaseChange₃ φ0 φ0') (hμ : ∀ g, 𝓕'.χ0.μ g = 𝓕.χ0.μ (L.ν (g, 1)).1) :
    ∀ t : bT D' c, 𝓕'.x0 (𝓕'.π t) = 𝓕.x0 (𝓕.π (τT t)) := by
  have h := pt_eq hI hS hTow (lvL L nn hnn) τ τT hτ hev 𝓕.anc.2.2.2.1 𝓕.hx0.1.2 (χ1 := toSmallerLevel nn hnn 𝓕'.χ0)
    (φ1 := φ0') (y1 := 𝓕'.x0.comp 𝓕'.π) hBC hμ 𝓕'.anc.2.2.2.1 (unramified_outside_of_isOld (D := D') 𝓕'.anc.2.1)
    ⟨_, 𝓕'.hx0.1.2.choose_spec.1.mono fun n h => h.2, 𝓕'.hx0.1.2.choose_spec.2⟩
  exact fun t => DFunLike.congr_fun h t

end ArtinGaloisProofs.F9_one
