import Gln.ArtinConjecture.GaloisFields.Families.FamilyModel.HeckePolynomials
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_fam
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies DatumLiesOver Off CanP WeightGroup Dg)

section
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ}

def tameBadPlaces (D : Datum B) : Set (Place B.p) := {w | Tame w ∧ w ∈ FamilyThroughAnchor.SR D}
def tameRamifiedPlaces (D : Datum B) (S : Setting B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Set (Place B.p) :=
  {w | w ∈ tameBadPlaces D ∧ ∃ g ∈ S.K, ∃ (v : QPlace) (w₀ : RamanujanSelberg.Pl D.K), w = g • Place.ofQ B.p v ∧ Lies v.ideal w₀ ∧
    ¬ ArtinGalois.Fam.UnrAt w₀ φ}

abbrev algE {k : PadicCoefficientRing₂ B.p} {m : ℕ} (e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (𝓕 : FamilyThroughAnchor 𝔊 φ) : Algebra (WeightAlgebra k m) 𝓕.TT :=
  ((algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT).comp e.toRingHom).toAlgebra

def mkFam (S : Setting B.p) (k : PadicCoefficientRing₂ B.p) (m : ℕ) (e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (𝓕 : FamilyThroughAnchor 𝔊 φ)
    (hcov : letI := algE e 𝓕; Cover k.O m 𝓕.TT) (hram : IsPrimeSet (S.F : Subgroup (𝔾 B.p)) (tameRamifiedPlaces D S φ))
    (hH : ∀ g ∈ S.K, ∀ x, HeckePolynomialAtPlace 𝓕 (g • x) = HeckePolynomialAtPlace 𝓕 x) (hcnl : CA.IsNormalCompleteNoetherianLocal 𝓕.HeckeRingScalarExtension) (hflat : Module.Flat 𝓕.TT 𝓕.HeckeRingScalarExtension)
    (hloc : IsLocalHom (algebraMap 𝓕.TT 𝓕.HeckeRingScalarExtension)) : Fam S k m where
  T := 𝓕.TT
  alg := algE e 𝓕
  cover := hcov
  ram := tameRamifiedPlaces D S φ
  lev := tameBadPlaces D
  ram_le := fun _ h => h.1
  lev_tame := fun _ h => h.1
  ram_set := hram
  H := HeckePolynomialAtPlace 𝓕
  H_deg := fun w _ _ => Hf_deg 𝓕 w
  H_smul := fun w _ g hg => hH g hg w
  TW := 𝓕.HeckeRingScalarExtension
  cnl := hcnl
  flat := hflat
  loc := hloc

theorem cover (F : FIn) {k : PadicCoefficientRing₂ B.p} {m : ℕ} (e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (𝓕 : FamilyThroughAnchor 𝔊 φ) :
    letI := algE e 𝓕; Cover k.O m 𝓕.TT := by
  letI := algE e 𝓕
  obtain ⟨hfin, hic, hloc, -⟩ := api F 𝓕
  refine ⟨inferInstance, hic, hloc, ?_, ?_⟩
  · show RingHom.Finite ((algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT).comp e.toRingHom)
    exact RingHom.Finite.comp (RingHom.finite_algebraMap.2 hfin) (RingHom.Finite.of_surjective _ e.surjective)
  · show Function.Injective ((algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT).comp e.toRingHom)
    intro x y h
    apply e.injective
    apply 𝓕.inj
    apply IsFractionRing.injective 𝓕.A (FractionRing 𝓕.A)
    exact congrArg Subtype.val h

theorem main (F : FIn) (hGL : PlacesBelowEventuallyEq) (hGS : BadPlacesGaloisStable) (hGF : BadPlaceCharsFinite) (hGM : FixedPlaceTranslation) (hIU : InvUnr) (hGT : WeightHeckeAlgebraCompleteFlat)
    (S : Setting B.p) (hF : ∀ g, g ∈ S.F ↔ toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D.F) (hK : ∀ g, g ∈ S.K ↔ toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D.K)
    (k : PadicCoefficientRing₂ B.p) (m : ℕ) (e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (𝓕 : FamilyThroughAnchor 𝔊 φ) : ∃ X : Fam S k m, Nonempty (IsFam 𝓕 e X) := by
  have hgal : D.IsGal := 𝓕.ok.2
  have hram : IsPrimeSet (S.F : Subgroup (𝔾 B.p)) (tameRamifiedPlaces D S φ) := by
    refine ⟨fun h hh w hw => ?_, (hGF B D).subset (Set.image_mono fun w hw => hw.1.2)⟩
    have hh0 : toAbsoluteGalois B.p h ∈ DworkFamily.St.Gal D.F := (hF h).1 hh
    obtain ⟨⟨⟨⟨l, hl⟩, hp⟩, hsr⟩, g, hg, v, w₀, rfl, hv, hu⟩ := hw
    obtain ⟨k', v', w₀', hk', hmv, hv', hmo⟩ := hGM B D h v w₀ hgal hh0 hv
    refine ⟨⟨⟨⟨l, ?_⟩, ?_⟩, hGS B D h hgal hh0 _ hsr⟩, h * g * h⁻¹ * k',
      mul_mem (S.K_galois.conj_mem h hh g hg) ((hK k').2 hk'), v', w₀', ?_, hv', fun hu' => hu ?_⟩
    · rw [Place.Aux.char_smul]; exact hl
    · intro hpp; apply hp; simpa [pPlaces, Place.Aux.char_smul] using hpp
    · rw [mul_smul, ← hmv, mul_smul, mul_smul, inv_smul_smul]
    · exact hIU B D c 𝔊 φ 𝓕 F (toAbsoluteGalois B.p h)⁻¹ w₀' w₀ ⟨inv_mem hh0, hgal _ (inv_mem hh0)⟩ hmo hu'
  obtain ⟨hd, hic, hlo, hno, -⟩ := F.f80 B D c 𝔊 φ 𝓕
  obtain ⟨hcpl, hflat, hloc⟩ := hGT B D c 𝔊 φ 𝓕 F
  have := hd; have := hic; have := hlo; have := hno
  have : IsAdicComplete (maximalIdeal 𝓕.HeckeRingScalarExtension) 𝓕.HeckeRingScalarExtension := hcpl
  have : CA.IsCNL 𝓕.HeckeRingScalarExtension := ⟨⟩
  have hcnl : CA.IsNormalCompleteNoetherianLocal 𝓕.HeckeRingScalarExtension := ⟨⟩
  refine ⟨mkFam S k m e 𝓕 (cover F e 𝓕) hram (fun g hg x => Hf_smul F hGL 𝓕 ((hK g).1 hg) x) hcnl hflat hloc,
    ⟨{ eT := RingEquiv.refl _
       alg := fun _ => rfl
       eW := RingEquiv.refl _
       algW := fun _ => rfl
       H := fun v w hv ho => ?_
       lev := fun _ => Iff.rfl
       ram := fun _ => Iff.rfl }⟩⟩
  show Polynomial.map (RingHom.id 𝓕.TT) (HeckePolynomialAtPlace 𝓕 (Place.ofSeq B.p v)) = 𝓕.FamilyHeckePolynomial w
  rw [Polynomial.map_id]
  exact Hf_eq F hGL 𝓕 ⟨1, v, by rw [map_one]; exact one_mem _, (one_smul _ _).symm, hv, ho⟩
end

theorem family_exists_of_galois_statements (hGL : PlacesBelowEventuallyEq) (hGS : BadPlacesGaloisStable) (hGF : BadPlaceCharsFinite) (hGM : FixedPlaceTranslation) (hIU : InvUnr) (hGT : WeightHeckeAlgebraCompleteFlat) :
    ArtinGalois.ReciprocityTheoremAssembly.N_K_fam := by
  intro _
  unfold K_fam
  intro F _ B Δ D A S _ fits c L k m b e _ _
  exact main (D := D.lev L.S L.h L.hq L.nn L.hnn) F hGL hGS hGF hGM hIU hGT S fits.F fits.K k m e L.𝓕
end ArtinGaloisProofs.rk_fam
