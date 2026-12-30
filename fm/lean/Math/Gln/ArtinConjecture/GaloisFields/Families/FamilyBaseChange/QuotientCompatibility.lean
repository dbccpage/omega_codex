import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.SameEigensystem
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam

theorem quot_map {R A A' : Type} [CommRing R] [CommRing A] [CommRing A'] (π : R →+* A) (π' : R →+* A')
    (hs : Function.Surjective π) (h : ∀ t, π t = 0 ↔ π' t = 0) : ∃ e : A →+* A', ∀ t, e (π t) = π' t := by
  have hker : RingHom.ker π ≤ RingHom.ker π' := fun t ht => by
    rw [RingHom.mem_ker] at ht ⊢; exact (h t).1 ht
  refine ⟨(Ideal.Quotient.lift _ π' hker).comp (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom, ?_⟩
  intro t
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingHom.quotientKerEquivOfSurjective_symm_apply]
  exact Ideal.Quotient.lift_mk _ _ _

def ofSmallerLevel {B : Base} {D' : Datum B} (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥) (χ : Arith (D'.lv nn hnn)) : Arith D' :=
  { μ := χ.μ, δ := χ.δ, cμ := χ.cμ, cδ := χ.cδ, fδ := χ.fδ, χ := χ.χ, fχ := χ.fχ, m := χ.m, m0 := χ.m0, eq := χ.eq }

theorem toSmallerLevel_ofSmallerLevel {B : Base} {D' : Datum B} (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥) (χ : Arith (D'.lv nn hnn)) :
    toSmallerLevel nn hnn (ofSmallerLevel nn hnn χ) = χ := rfl

set_option maxHeartbeats 800000 in
theorem isForm_of_level_le {B : Base} {D' : Datum B} {nn : Ideal (𝓞 D'.F)} {hnn : nn ≠ ⊥} (hle : nn ≤ D'.nn) {n : ℕ}
    {χ : Arith D'} {φ : RamanujanSelberg.G D'.K D'.N → ℂ} (h : IsForm n χ φ) :
    IsForm (D := D'.lv nn hnn) n (toSmallerLevel nn hnn χ) φ := by
  obtain ⟨h1, h2, h3, h4, ⟨ψ, hψ, hne, hfix⟩, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, ⟨ψ, hψ, hne, fun w hw k hk g => hfix w hw k ?_ g⟩, h6, h7⟩
  obtain ⟨k1, k2, k3⟩ := hk
  exact ⟨k1, k2, fun i j => by obtain ⟨x, hx, hv⟩ := k3 i j; exact ⟨x, hle hx, hv⟩⟩

set_option maxHeartbeats 800000 in
theorem limOf_of_level_le {B : Base} {D' : Datum B} {c : Coef B} {nn : Ideal (𝓞 D'.F)} {hnn : nn ≠ ⊥} (hle : nn ≤ D'.nn)
    {χ : Arith D'} {y : bT D' c →+* DworkFamily.St.Ql B.p} {Fs : ℕ → RamanujanSelberg.G D'.K D'.N → ℂ} (h : LimOf χ y Fs) :
    LimOf (D := D'.lv nn hnn) (toSmallerLevel nn hnn χ) y Fs := by
  exact ⟨h.choose, h.choose_spec.1.mono fun n h => ⟨isForm_of_level_le hle h.1, h.2⟩, h.choose_spec.2⟩

set_option maxHeartbeats 800000 in
theorem limOf_lv' {B : Base} {D' : Datum B} {c : Coef B} {nn : Ideal (𝓞 D'.F)} {hnn : nn ≠ ⊥} (hle : nn ≤ D'.nn)
    {χ : Arith D'} {y : bT D' c →+* DworkFamily.St.Ql B.p} {y'' : bT (D'.lv nn hnn) c →+* DworkFamily.St.Ql B.p}
    (hy : ∀ t : bT (D'.lv nn hnn) c, y t = y'' t) {Fs : ℕ → RamanujanSelberg.G D'.K D'.N → ℂ} (h : LimOf χ y Fs) :
    LimOf (D := D'.lv nn hnn) (toSmallerLevel nn hnn χ) y'' Fs :=
  ⟨h.choose, h.choose_spec.1.mono fun n h => ⟨isForm_of_level_le hle h.1, h.2⟩, fun t => by
    rw [← hy t]; exact h.choose_spec.2 t⟩

theorem map_algebraMap_A_eq_algebraMap_sm [CanP] (hS : WeightRingProperties) {B : Base} {D D₁ : Datum B} {c : Coef B} (L : DatumLiesOver D D₁) {𝔊 : Loci D c}
    {𝔊₁ : Loci D₁ c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {φ1 : RamanujanSelberg.G D₁.K D₁.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (𝓕₁ : FamilyThroughAnchor 𝔊₁ φ1)
    (τT : bT D₁ c →+* bT D c)
    (hlim : ∀ s' x', IsLimS D₁ c s' x' → ∃ s, τT (levelwiseAlgebraMap D₁ c s') = levelwiseAlgebraMap D c s ∧ IsLimS D c s (L.sm c x'))
    (fA : 𝓕₁.A →+* 𝓕.A) (hfA : fA.comp 𝓕₁.π = 𝓕.π.comp τT) (a : WeightDiamondIwasawaAlgebra D₁ c) :
    fA (algebraMap (WeightDiamondIwasawaAlgebra D₁ c) 𝓕₁.A a) = algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A (L.sm c a) := by
  obtain ⟨l, hsurj, hl⟩ := (hS B D₁ c).2.1
  obtain ⟨s', rfl⟩ := hsurj a
  have h1 : IsLimS D₁ c s' (l s') := (hl s' _).2 rfl
  obtain ⟨s, hs, hs2⟩ := hlim _ _ h1
  rw [← 𝓕₁.compat s' _ h1, ← 𝓕.compat s _ hs2, ← hs]
  exact congrArg (fun φ => φ (levelwiseAlgebraMap D₁ c s')) hfA

end ArtinGaloisProofs.F9_one
