import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.Density
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam

theorem satAt_of_sat {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ)
    (hs : ArtinGalois.Aut.Sph φ) {w : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : RamanujanSelberg.Sat w φ a) : SatAt w φ a :=
  ⟨φ, Submodule.subset_span ⟨hs, hc, Filter.Eventually.of_forall fun _ _ h => h⟩, hc.ne, h⟩

theorem good_comp_of_apply_ne_zero [CanP] (hUp : Up) (hFk : FamilyThroughAnchorTheorems) (hS : WeightRingProperties) {B : Base} {D₁ : Datum B} {c : Coef B} {𝔊₁ : Loci D₁ c}
    {φ1 : RamanujanSelberg.G D₁.K D₁.N → ℂ} (𝓕₁ : FamilyThroughAnchor 𝔊₁ φ1) {R : Type} [CommRing R] (g : 𝓕₁.A →+* R)
    (x0R : R →+* DworkFamily.St.Ql B.p) (hx0 : x0R.comp g = 𝓕₁.x0) :
    ∃ b : R, x0R b ≠ 0 ∧ ∀ (L : Type) [Field L] (y : R →+* L), y b ≠ 0 → 𝔊₁.good L ((y.comp g).comp 𝓕₁.π) := by
  obtain ⟨H, C, hC, h0, -⟩ := hUp.spec B D₁ c 𝔊₁ 𝓕₁.ok.1 𝓕₁.can
  subst hC
  obtain ⟨hP, -⟩ := (hFk B D₁ c H C 𝓕₁.can h0).2 φ1 𝓕₁
  obtain ⟨-, -, -, -, x0, hx0', ⟨J, -, ⟨a, ha, hxa⟩, hJ, -⟩, -⟩ := hP
  have hxe : x0 = 𝓕₁.x0 := by
    have hδ := 𝓕₁.anc.2.2.2.1
    obtain ⟨f1, hf1, hl1⟩ := hx0'.1.2
    obtain ⟨f2, hf2, hl2⟩ := 𝓕₁.hx0.1.2
    have hc := isLim_unique hl1 hl2 (by
      filter_upwards [hf1, hf2] with n a b
      exact eigensystem_unique_of_satake hS (lev_of hδ n) (fun w => exists_satake_of_unramified (unramified_outside_of_isOld 𝓕₁.anc.2.1 w.1
        fun ⟨v, hv, hov⟩ => w.2 ⟨v, Or.inl hv, hov⟩)) a.2 b.2)
    refine RingHom.ext fun z => ?_
    obtain ⟨t, rfl⟩ := 𝓕₁.surj z
    exact congrArg (fun φ => φ t) hc
  refine ⟨g a, ?_, fun L _ y hy => (hJ L (y.comp g)).2 ⟨a, ha, hy⟩⟩
  rw [← RingHom.comp_apply, hx0, ← hxe]
  exact hxa

theorem exists_spherical_invariant_approximants [CanP] (hUp : Up) {B : Base} {D₁ : Datum B} {c : Coef B} {𝔊₁ : Loci D₁ c}
    {φ1 : RamanujanSelberg.G D₁.K D₁.N → ℂ} (𝓕₁ : FamilyThroughAnchor 𝔊₁ φ1) (χ : Arith D₁) (y : bT D₁ c →+* DworkFamily.St.Ql B.p)
    (hfin : IsOfFinOrder χ.μ) (hO : LiesOverCharacter χ y) (hg : 𝔊₁.good _ y) :
    ∃ Fs, LimOf χ y Fs ∧ ∀ᶠ n in NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs n) ∧ IsInv (Fs n) := by
  obtain ⟨H, C, hC, h0, -⟩ := hUp.spec B D₁ c 𝔊₁ 𝓕₁.ok.1 𝓕₁.can
  subst hC
  obtain ⟨Fs, hL, hev⟩ := (hUp.f73 B D₁ c H C h0 χ y hfin hO hg.2.1.1.2.1).2 hg
  exact ⟨Fs, hL, hev.mono fun n h => ⟨h.1, h.2.1⟩⟩

theorem approximants_eigensystem_unique [CanP] (hUp : Up) (hFk : FamilyThroughAnchorTheorems) {B : Base} {D₁ : Datum B} {c : Coef B} {𝔊₁ : Loci D₁ c}
    {φ1 : RamanujanSelberg.G D₁.K D₁.N → ℂ} (𝓕₁ : FamilyThroughAnchor 𝔊₁ φ1) (χ : Arith D₁) (y : 𝓕₁.A →+* DworkFamily.St.Ql B.p)
    (hg : 𝔊₁.good _ (y.comp 𝓕₁.π)) (hfin : IsOfFinOrder χ.μ) (hE : EvSr χ (y.comp (algebraMap (WeightDiamondIwasawaAlgebra D₁ c) 𝓕₁.A)))
    (Fs Fs' : ℕ → RamanujanSelberg.G D₁.K D₁.N → ℂ)
    (h1 : LimOf χ (y.comp 𝓕₁.π) Fs) (h1' : ∀ᶠ n in NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs n) ∧ IsInv (Fs n))
    (h2 : LimOf χ (y.comp 𝓕₁.π) Fs') (h2' : ∀ᶠ n in NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs' n) ∧ IsInv (Fs' n)) :
    ∀ᶠ n in NatHyperfilter₂, ∀ f f' : AbstractLevelHeckeAlgebra D₁ c n →+* DworkFamily.St.Ql B.p, EvF n χ (Fs n) f → EvF n χ (Fs' n) f' → f = f' := by
  obtain ⟨H, C, hC, h0, -⟩ := hUp.spec B D₁ c 𝔊₁ 𝓕₁.ok.1 𝓕₁.can
  subst hC
  obtain ⟨hP, -⟩ := (hFk B D₁ c H C 𝓕₁.can h0).2 φ1 𝓕₁
  obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := hP
  exact (hc χ y ⟨hg, hfin, hE⟩).2 Fs Fs' ⟨h1, h1'⟩ ⟨h2, h2'⟩

theorem baseChange_of_same_eigensystem {B : Base} {D₁ : Datum B} {c : Coef B} {n : ℕ} {K : DworkFamily.St.Fld} [NumberField K]
    {φ : RamanujanSelberg.G K D₁.N → ℂ} {ψ F : RamanujanSelberg.G D₁.K D₁.N → ℂ} {χ χ' : Arith D₁} {g : AbstractLevelHeckeAlgebra D₁ c n →+* DworkFamily.St.Ql B.p}
    (hbc : IsCuspidalBaseChange₃ φ ψ) (hψ : EvF n χ ψ g) (hF : EvF n χ' F g) (hc : RamanujanSelberg.IsCuspForm F) (hs : ArtinGalois.Aut.Sph F) : IsCuspidalBaseChange₃ φ F := by
  refine ⟨hbc.1, hc, hbc.2.2.1, hs, ?_⟩
  filter_upwards [hbc.2.2.2.2, hs, (ArtinGaloisProofs.F8E_7a.in_finite (D := D₁) n).compl_mem_cofinite] with w' h1 h2 h3
  intro w e a hd ha
  have hψa := h1 w e a hd ha
  obtain ⟨b, hb⟩ := h2
  have hw : ¬ D₁.LiesAbovePlaceSet₂ (↑D₁.S0 ∪ D₁.AuxiliaryPlaceSet₂ n) w' := h3
  have e1 := map_heckePolynomial_eq_eulerFactor hψ ⟨w', hw⟩ (satAt_of_sat hbc.2.1 hbc.2.2.2.1 hψa)
  have e2 := map_heckePolynomial_eq_eulerFactor hF ⟨w', hw⟩ (satAt_of_sat hc hs hb)
  have hab : a.map (· ^ e) = b := by
    have hca : (a.map (· ^ e)).card = b.card := by rw [hψa.1, hb.1]
    have := e1.symm.trans e2
    rw [ArtinGaloisProofs.F8E_7a.hp_eq, ArtinGaloisProofs.F8E_7a.hp_eq] at this
    have h' := ArtinGaloisProofs.F8E_7a.mult_ext (by simpa using hca) this
    exact Multiset.map_injective B.iC.symm.injective h'
  rw [hab]; exact hb

end ArtinGaloisProofs.F9_one
