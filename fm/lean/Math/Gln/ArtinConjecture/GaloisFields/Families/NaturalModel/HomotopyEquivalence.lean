import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.ProductChainMaps
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NaturalModelProductMap
open ArtinGalois.Fam
open DworkFamily.St (Ql)

def homotopyEquivOfIsoTrans {R : Type} [CommRing R] {Z P Q K : CochainComplex (ModuleCat R) ℕ} (a1 : Z ⟶ P) (b1 : P ⟶ Z)
    (h1 : Nonempty (Homotopy (a1 ≫ b1) (𝟙 _)) ∧ Nonempty (Homotopy (b1 ≫ a1) (𝟙 _))) (T : Q ≅ P)
    (a2 : Q ⟶ K) (b2 : K ⟶ Q)
    (h2 : Nonempty (Homotopy (a2 ≫ b2) (𝟙 _)) ∧ Nonempty (Homotopy (b2 ≫ a2) (𝟙 _))) : HomotopyEquiv Z K :=
  (HomotopyEquiv.mk a1 b1 h1.1.some h1.2.some).trans
    ((HomotopyEquiv.ofIso T.symm).trans (HomotopyEquiv.mk a2 b2 h2.1.some h2.2.some))

theorem homotopyEquivOfIsoTrans_hom {R : Type} [CommRing R] {Z P Q K : CochainComplex (ModuleCat R) ℕ} (a1 : Z ⟶ P) (b1 : P ⟶ Z)
    (h1 : Nonempty (Homotopy (a1 ≫ b1) (𝟙 _)) ∧ Nonempty (Homotopy (b1 ≫ a1) (𝟙 _))) (T : Q ≅ P)
    (a2 : Q ⟶ K) (b2 : K ⟶ Q)
    (h2 : Nonempty (Homotopy (a2 ≫ b2) (𝟙 _)) ∧ Nonempty (Homotopy (b2 ≫ a2) (𝟙 _))) (q : ℕ) (x : Z.X q) :
    ((homotopyEquivOfIsoTrans a1 b1 h1 T a2 b2 h2).hom.f q).hom x = (a2.f q).hom ((T.inv.f q).hom ((a1.f q).hom x)) := rfl

theorem homotopyEquivOfIsoTrans_inv {R : Type} [CommRing R] {Z P Q K : CochainComplex (ModuleCat R) ℕ} (a1 : Z ⟶ P) (b1 : P ⟶ Z)
    (h1 : Nonempty (Homotopy (a1 ≫ b1) (𝟙 _)) ∧ Nonempty (Homotopy (b1 ≫ a1) (𝟙 _))) (T : Q ≅ P)
    (a2 : Q ⟶ K) (b2 : K ⟶ Q)
    (h2 : Nonempty (Homotopy (a2 ≫ b2) (𝟙 _)) ∧ Nonempty (Homotopy (b2 ≫ a2) (𝟙 _))) (q : ℕ) (y : K.X q) :
    ((homotopyEquivOfIsoTrans a1 b1 h1 T a2 b2 h2).inv.f q).hom y = (b1.f q).hom ((T.hom.f q).hom ((b2.f q).hom y)) := rfl

set_option maxHeartbeats 800000 in
theorem join : NaturalBothMapsOfShapiro := by
  intro hSh hH hM hFP
  unfold NaturalFiniteModelBothMaps
  intro h1 h2 h3 h4 B D c W0 C hN hS' hC n χ f φ hμ hm hL hcusp hsph hev hn1 hnu I hI hfin hcpl hopen πU _
  obtain ⟨hloc, c1, hc1⟩ :=
    hM h1 h2 h3 h4 B D c W0 C hN hS' hC n χ f φ hμ hm hL hcusp hsph hev hn1 hnu I hI hfin hcpl hopen
  refine ⟨c1, fun cc hcc => ?_⟩
  obtain ⟨hc, hTF, hrest⟩ := hc1 cc hcc
  let _ := imageRingAlgebra f
  obtain ⟨r, g, d, hcov, hdis, ρA, eA, heA, hR⟩ := hrest
  have hF := fun i : Fin r => hFP B D n cc (g i) hc hTF
  choose Fr nn hcd using hF
  have := hloc
  obtain ⟨rkZ, dZ, hdd, hb, a1, b1, hh1, na1, nb1⟩ :=
    hH r (fun i => arithmeticStabiliser D (LevelSubgroup D n cc) (g i)) Fr nn hcd (chS f).range d ρA
  obtain ⟨a2, b2, hh2, n2⟩ := hSh B D (LevelSubgroup D n cc) r g hcov hdis
  let EA := homotopyEquivOfIsoTrans (a1 _ (RingHom.id (chS f).range)) (b1 _ (RingHom.id (chS f).range)) (hh1 _ _)
    (piIso fun i => cochIso _ _ eA (heA i)) (a2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))
    (b2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))) (hh2 _ _ _)
  refine ⟨rkZ, dZ, hdd, hb, EA.hom, EA.inv, ⟨EA.homotopyHomInvId⟩, ⟨EA.homotopyInvHomId⟩, ?_⟩
  intro R _ _ φR hφ ε hε
  obtain ⟨hsm, heq, e, he, hen⟩ := hR R φR hφ ε hε
  let ER := homotopyEquivOfIsoTrans (a1 R φR) (b1 R φR) (hh1 _ _)
    (piIso fun i => cochIso _ _ e (he i)) (a2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
    (b2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)) (hh2 _ _ _)
  refine ⟨ER.hom, ER.inv, ⟨ER.homotopyHomInvId⟩, ⟨ER.homotopyInvHomId⟩, ?_⟩
  have hN2 := n2 (chS f).range R _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))
    (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) φR (AddMonoidHom.mk' (coefficientChangeMap₂ W0 f φR hφ) (fun x y => by unfold coefficientChangeMap₂; exact map_add _ x y)) hsm heq
  have hinv : ∀ y : Fin d → (chS f).range, e.symm (fun k => φR (y k)) = coefficientChangeMap₂ W0 f φR hφ (eA.symm y) := by
    intro y
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, hen, LinearEquiv.apply_symm_apply]
  intro ΨA ΨR hΨ q v
  change (ER.inv.f q).hom ((ΨR.f q).hom ((ER.hom.f q).hom (fun k => φR (v k)))) =
    fun k => φR ((EA.inv.f q).hom ((ΨA.f q).hom ((EA.hom.f q).hom v)) k)
  have e1 : (ER.hom.f q).hom (fun k => φR (v k)) = ((a2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)).f q).hom
      (((piIso fun i => cochIso _ _ e (he i)).inv.f q).hom (((a1 R φR).f q).hom (fun k => φR (v k)))) := rfl
  have e2 : (EA.hom.f q).hom v = ((a2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))).f q).hom
      (((piIso fun i => cochIso _ _ eA (heA i)).inv.f q).hom (((a1 _ (RingHom.id (chS f).range)).f q).hom v)) := rfl
  have e3 : ∀ y, (ER.inv.f q).hom y = ((b1 R φR).f q).hom (((piIso fun i => cochIso _ _ e (he i)).hom.f q).hom
      (((b2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)).f q).hom y)) := fun _ => rfl
  have e4 : ∀ y, (EA.inv.f q).hom y = ((b1 _ (RingHom.id (chS f).range)).f q).hom
      (((piIso fun i => cochIso _ _ eA (heA i)).hom.f q).hom
      (((b2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))).f q).hom y)) := fun _ => rfl
  rw [e1, e2, e3, e4]
  have hw := hN2.1 q
    (((piIso fun i => cochIso _ _ eA (heA i)).inv.f q).hom (((a1 _ (RingHom.id (chS f).range)).f q).hom v))
    (((piIso fun i => cochIso _ _ e (he i)).inv.f q).hom (((a1 R φR).f q).hom (fun k => φR (v k))))
    (fun i σ => by
      show e.symm (((a1 R φR).f q).hom (fun k => φR (v k)) i σ) =
        coefficientChangeMap₂ W0 f φR hφ (eA.symm (((a1 _ (RingHom.id (chS f).range)).f q).hom v i σ))
      rw [na1]
      exact hinv _)
  have hz := hΨ q _ _ (fun σ z => hw σ z)
  have hb2 := hN2.2 q _ _ (fun σ z => hz σ z)
  refine Eq.trans ?_ (nb1 R φR q _)
  congr 1
  funext i σ
  show e (((b2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)).f q).hom _ i σ) = _
  rw [hb2 i σ]
  exact hen _

end ArtinGaloisProofs.NaturalModelProductMap
