import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.FreeResolution
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StabilizerResolution
import Gln.ArtinConjecture.GaloisFields.Families.ShapiroLemma.Main
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HomologyMapBijective
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem bij_iso {R : Type} [CommRing R] {X Y : ModuleCat R} (f : X ⟶ Y) [IsIso f] : Function.Bijective f.hom :=
  ConcreteCategory.bijective_of_isIso f

theorem bij_homologyMap_iso {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat R) ℕ} (e : K ≅ L) (i : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap e.hom i).hom := by
  have : IsIso (HomologicalComplex.homologyMap e.hom i) :=
    (HomologicalComplex.homologyMapIso e i).isIso_hom
  exact bij_iso _

theorem bijective_homologyMap_homotopyEquiv {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat R) ℕ} (e : HomotopyEquiv K L)
    (i : ℕ) : Function.Bijective (HomologicalComplex.homologyMap e.hom i).hom := by
  have : IsIso (HomologicalComplex.homologyMap e.hom i) := (e.toHomologyIso i).isIso_hom
  exact bij_iso _

theorem bij_comp {R : Type} [CommRing R] {K L M : CochainComplex (ModuleCat R) ℕ} (f : K ⟶ L) (g : L ⟶ M) (i : ℕ)
    (hf : Function.Bijective (HomologicalComplex.homologyMap f i).hom)
    (hg : Function.Bijective (HomologicalComplex.homologyMap g i).hom) :
    Function.Bijective (HomologicalComplex.homologyMap (f ≫ g) i).hom := by
  rw [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]
  exact hg.comp hf

end ArtinGaloisProofs.HomologyMapBijective

open ArtinGaloisProofs.HomologyMapBijective in
theorem ArtinGalois.Fam.naturalFiniteModelOfParts_holds : ArtinGalois.Fam.NaturalFiniteModelOfParts := by
  unfold ArtinGalois.Fam.NaturalFiniteModelOfParts
  intro hH hS hM
  unfold NaturalFiniteModel
  intro h1 h2 h3 h4 B D c W0 C hN hS' hC n χ f φ hμ hm hL hcusp hsph hev hn1 hnu I hI hfin hcpl hopen πU _
  obtain ⟨hloc, c1, hc1⟩ := hM h1 h2 h3 h4 B D c W0 C hN hS' hC n χ f φ hμ hm hL hcusp hsph hev hn1 hnu I hI hfin hcpl hopen
  refine ⟨c1, fun cc hcc => ?_⟩
  obtain ⟨hc, hTF, r, g, d, hcov, hdis, hρ⟩ := hc1 cc hcc
  choose ρA hρA using hρ
  have hF := fun i : Fin r => levelStabiliserTypeFPInfinity_holds B D n cc (g i) hc hTF
  choose Fr nn hcd using hF
  have hZ := fun i : Fin r => hH (arithmeticStabiliser D (LevelSubgroup D n cc) (g i)) (Fr i) (nn i) (hcd i) (chS f).range d (ρA i)
  choose rk dZ hdd hb hG using hZ
  obtain ⟨rkZ, dS, hdS, hbS, hGS⟩ := hS (chS f).range r rk dZ hdd hb
  refine ⟨rkZ, dS, hdS, hbS, ?_⟩
  intro R _ _ φR ho ε hε
  have he := fun i : Fin r => hρA i R φR ho ε hε
  choose e he using he
  let ρ := twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε
  let iso : ∀ i, Rep.of (stabRep D (LevelSubgroup D n cc) ρ (g i)) ≅ Rep.of (matRep (ρA i) φR) := fun i =>
    Rep.mkIso (Representation.Equiv.mk (e i) (fun γ => LinearMap.ext fun x => he i γ x))
  have hGi := fun i : Fin r => hG i R φR
  choose Gi hGi using hGi
  let K : Fin r → CochainComplex (ModuleCat R) ℕ := fun i =>
    groupCohomology.inhomogeneousCochains (Rep.of (stabRep D (LevelSubgroup D n cc) ρ (g i)))
  let G : ∀ i, K i ⟶ BaseChangedMatrixComplex (dZ i) (hdd i) φR := fun i =>
    ((groupCohomology.cochainsFunctor R _).mapIso (iso i)).hom ≫ Gi i
  have hGb : ∀ i j, Function.Bijective (HomologicalComplex.homologyMap (G i) j).hom := fun i j =>
    bij_comp _ _ j (bij_homologyMap_iso _ j) (hGi i j)
  obtain ⟨G', hG'⟩ := hGS R φR K G hGb
  obtain ⟨hE⟩ := shapiroStabiliserDecomposition_holds B D (LevelSubgroup D n cc) r g ρ hcov hdis
  exact ⟨hE.hom ≫ G', fun i => bij_comp _ _ i (bijective_homologyMap_homotopyEquiv hE i) (hG' i)⟩
