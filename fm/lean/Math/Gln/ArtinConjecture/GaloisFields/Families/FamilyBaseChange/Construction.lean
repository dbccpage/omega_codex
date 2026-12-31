import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.TestElement
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.ExistenceStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam ArtinGalois.Fam.F9_one

theorem tt_map' {R A A' : Type} [CommRing R] [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A']
    (π : R →+* A) (π' : R →+* A') (hs : Function.Surjective π) (hs' : Function.Surjective π')
    (h : ∀ t, π t = 0 ↔ π' t = 0) :
    ∃ g : integralClosure A (FractionRing A) →+* integralClosure A' (FractionRing A'),
      ∀ t, g (algebraMap A _ (π t)) = algebraMap A' _ (π' t) := by
  have hker : RingHom.ker π = RingHom.ker π' := by
    ext t; simp only [RingHom.mem_ker]; exact h t
  let e : A ≃+* A' := ((RingHom.quotientKerEquivOfSurjective hs).symm.trans
    (Ideal.quotEquivOfEq hker)).trans (RingHom.quotientKerEquivOfSurjective hs')
  have he : ∀ t, e (π t) = π' t := by
    intro t
    simp only [e, RingEquiv.trans_apply, RingHom.quotientKerEquivOfSurjective_symm_apply,
      Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  let E : FractionRing A ≃+* FractionRing A' := IsFractionRing.ringEquivOfRingEquiv e
  have hE : ∀ a, E (algebraMap A _ a) = algebraMap A' _ (e a) := fun a =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e a
  have hint : ∀ x : integralClosure A (FractionRing A), E x ∈ integralClosure A' (FractionRing A') := by
    intro x
    exact IsIntegral.map_of_comp_eq e.toRingHom E.toRingHom (RingHom.ext fun a => (hE a).symm) x.2
  refine ⟨RingHom.codRestrict (E.toRingHom.comp (integralClosure A (FractionRing A)).val.toRingHom) _ hint, ?_⟩
  intro t
  apply Subtype.ext
  show E (algebraMap A (FractionRing A) (π t)) = algebraMap A' (FractionRing A') (π' t)
  rw [hE, he]

theorem unramified_outside_of_isOld {B : Base} {D : Datum B} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsOld χ φ) :
    ∀ w, ¬ D.LiesAbovePlaceSet₂ ↑D.S0 w → ArtinGalois.Aut.Unr w φ := fun w hw =>
  h.1.2.2.2.1 w fun ⟨v, hv, hov⟩ => hw ⟨v, by simpa [Datum.AuxiliaryPlaceSet₂] using hv, hov⟩

theorem good_x0 [CanP] (hUp : Up) (hFk : FamilyThroughAnchorTheorems) {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) : 𝔊.good _ (𝓕.x0.comp 𝓕.π) := by
  obtain ⟨H, C, hC, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  subst hC
  exact ((hFk B D c H C 𝓕.can h0).2 φ0 𝓕).2.2.2.2.1

def lvL {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥) : DatumLiesOver D (D'.lv nn hnn) :=
  { hF := L.hF, reach := L.reach, hP := L.hP, ρ := L.ρ, hR := L.hR, ν := L.ν, cont := L.cont, νW := L.νW,
    νD := L.νD }

def toSmallerLevel {B : Base} {D' : Datum B} (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥) (χ : Arith D') : Arith (D'.lv nn hnn) :=
  { μ := χ.μ, δ := χ.δ, cμ := χ.cμ, cδ := χ.cδ, fδ := χ.fδ, χ := χ.χ, fχ := χ.fχ, m := χ.m, m0 := χ.m0, eq := χ.eq }

theorem baseChangeMap_of_parts [CanP] (hS : WeightRingProperties) {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : FamilyThroughAnchor 𝔊 φ0) {D' : Datum B} (L : DatumLiesOver D D') {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} (𝓕' : FamilyThroughAnchor 𝔊' φ0')
    (τT : bT D' c →+* bT D c)
    (hlim : ∀ s' x', IsLimS D' c s' x' → ∃ s, τT (levelwiseAlgebraMap D' c s') = levelwiseAlgebraMap D c s ∧ IsLimS D c s (L.sm c x'))
    (f : 𝓕'.TT →+* 𝓕.TT)
    (hpow : ∀ (w' : ℕ → RamanujanSelberg.Pl D'.K) (w : ℕ → RamanujanSelberg.Pl D.K) (e : ℕ), Off D' w' → Off D w →
      (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w' n) (w n) e) → PowRoots D.N e (𝓕.FamilyHeckePolynomial w) ((𝓕'.FamilyHeckePolynomial w').map f))
    (hpt : ∀ t, 𝓕'.x0 (𝓕'.π t) = 𝓕.x0 (𝓕.π (τT t)))
    (hf : ∀ t, f (𝓕'.πT t) = 𝓕.πT (τT t))
    (happr : ∃ h : 𝓕.A, 𝓕.x0 h ≠ 0 ∧ ∀ χ x Fs, 𝓕.Appr χ x Fs → x (algebraMap 𝓕.A 𝓕.TT h) ≠ 0 →
      ∃ χ' Fs', 𝓕'.Appr χ' (x.comp f) Fs' ∧ ∀ᶠ n in NatHyperfilter₂, IsCuspidalBaseChange₃ (Fs n) (Fs' n)) :
    IsFamilyBaseChangeMap 𝓕' 𝓕 L f := by
  refine ⟨⟨map_algebraMap_TT_eq_algebraMap_sm hS L 𝓕 𝓕' τT hlim f hf, hpow⟩, ?_, ?_, happr⟩
  · intro a'
    obtain ⟨t, rfl⟩ := 𝓕'.surj a'
    exact ⟨𝓕.π (τT t), hf t⟩
  · intro x hx
    ext a'
    obtain ⟨t, rfl⟩ := 𝓕'.surj a'
    show x (f (𝓕'.πT t)) = 𝓕'.x0 (𝓕'.π t)
    rw [hpt t, hf t, ← hx]
    rfl

end ArtinGaloisProofs.F9_one
