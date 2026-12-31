import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.LatticeFree
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.TwistMultiplicative
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.CoefficientNaturality
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.HomotopyEquivalence
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.Main
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.GroupCohomologyNaturality
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StabilizerResolution
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightModuleCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem latticeBaseChange_add {B : Base} {D : Datum B} {c : Coef B} {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p)
    {R : Type} [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)
    (hφ : ∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o)
    (x y : @MaW B D c _ _ (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range _ (rangeCoefficientAlgebra f0)) :
    bcW W f0 φR hφ (x + y) = bcW W f0 φR hφ x + bcW W f0 φR hφ y := by
  letI := rangeCoefficientAlgebra f0
  exact map_add (LinearMap.rTensor (WeylModuleLattice (CoeffIntegerSubring c) W) (bcO f0 φR hφ)) x y

set_option maxHeartbeats 1600000 in
theorem twistedWeightFreeModel_holds : TwistedWeightFreeModel := by
  unfold TwistedWeightFreeModel
  intro _ _ _ _ B D c W0 C hOK _ χ f0 _ _ _ hle hunit I _ _ _ W ε εA cc U Uw hD
  letI := rangeCoefficientAlgebra f0
  have hloc : IsLocalRing f0.range := by
    have hiff : ∀ a : f0.range, a ∈ nonunits _ ↔ ‖(a : Ql B.p)‖ < 1 := fun a => by
      refine ⟨fun ha => lt_of_le_of_ne (hle a) fun h => ha (hunit a h), fun ha hu => ?_⟩
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have h1 : ‖(a : Ql B.p)‖ * ‖(v : Ql B.p)‖ = 1 := by
        rw [← norm_mul, ← Subring.coe_mul, hv, Subring.coe_one, norm_one]
      have := mul_le_of_le_one_right (norm_nonneg (a : Ql B.p)) (hle v)
      linarith
    refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
    rw [hiff] at ha hb ⊢
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (a : Ql B.p) b) (max_lt ha hb)
  obtain ⟨w, hw, htf⟩ := hOK.2
  have hTF : HasTorsionFreeLocalFactor (LevelSubgroup D 0 cc) := levelHasTorsionFreeFactor_holds D 0 cc w hw htf
  have h6 := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D 0 cc
  obtain ⟨r0, g0, hg0⟩ := double_coset_decomposition_holds B D (LevelSubgroup D 0 cc) h6.2.1 h6.2.2
  obtain ⟨r, g, hcov, hdis⟩ := ArtinGaloisProofs.NaturalModelLevels.reps (iK D) (LevelSubgroup D 0 cc) g0 hg0
  obtain ⟨hT, -, -, -, hεA, -⟩ := hD
  have hmb := eps_mul_or_bot W f0 ε εA cc hT hεA
  let εM : LevelSubgroup D 0 cc →* f0.rangeˣ :=
    if hm : (∀ u v : LevelSubgroup D 0 cc, εA (u * v).1 = εA u.1 * εA v.1) then MonoidHom.mk' (fun u => εA u.1) hm else 1
  let act : LevelSubgroup D 0 cc →* PadicGeneralLinearProduct D := MonoidHom.mk' (fun u => pPart D u.1) fun u v => pPart_mul u.1 v.1
  have hrep : ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R) (u : LevelSubgroup D 0 cc)
      (x : MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R),
      twRep (WeylModuleLattice (CoeffIntegerSubring c) W) R act (fun u => Units.map φR.toMonoidHom (εM u)) u x = twistedLatticeRep W εA R φR cc u x := by
    intro R _ _ φR u x
    rcases hmb with hm | hb
    · have e : (fun u => Units.map φR.toMonoidHom (εM u)) =
          (fun u : LevelSubgroup D 0 cc => Units.map φR.toMonoidHom (εA u.1)) := by
        funext u
        simp only [εM, dif_pos hm]
        rfl
      rw [e]
      rfl
    · have hz : ∀ z : MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R, z = 0 := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => rfl
        | tmul a v =>
          have hv : v = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 hb v v.2)
          rw [hv, TensorProduct.tmul_zero]
        | add x y hx hy => rw [hx, hy, add_zero]
      exact (hz _).trans (hz _).symm
  haveI := moduleFree_Vlam c W
  haveI := moduleFinite_Vlam c W
  obtain ⟨d, M, eA, hA, hM⟩ := ArtinGaloisProofs.NaturalModelCoefficientNaturality.natTw (A := f0.range) (WeylModuleLattice (CoeffIntegerSubring c) W) act hT.1 εM
  have hA' : ∀ u x, eA (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc u x) = M u *ᵥ eA x := fun u x => by
    rw [← hrep f0.range (RingHom.id f0.range) u x]
    have e : (fun u => Units.map (RingHom.id f0.range).toMonoidHom (εM u)) = ⇑εM := funext fun u => Units.ext rfl
    rw [e]
    exact hA u x
  let ρA : ∀ i, arithmeticStabiliser D (LevelSubgroup D 0 cc) (g i) →* Matrix (Fin d) (Fin d) f0.range := fun i => M.comp (stabMap D _ (g i))
  have heA : ∀ i γ x, eA (stabRep D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc) (g i) γ x) =
      matRep (ρA i) (RingHom.id f0.range) γ (eA x) := fun i γ x => hA' (stabMap D _ (g i) γ) x
  have hR : ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)
      (hφ : ∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o),
      (∀ (s : f0.range) x, bcW W f0 φR hφ (s • x) = φR s • bcW W f0 φR hφ x) ∧
      (∀ u x, bcW W f0 φR hφ (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc u x) =
        twistedLatticeRep W εA R φR cc u (bcW W f0 φR hφ x)) ∧
      ∃ e : MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R ≃ₗ[R] (Fin d → R),
        (∀ i γ x, e (stabRep D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) (g i) γ x) = matRep (ρA i) φR γ (e x)) ∧
        ∀ x, e (bcW W f0 φR hφ x) = fun k => φR (eA x k) := by
    intro R _ _ φR hφ
    obtain ⟨e, he, hn⟩ := hM R φR hφ (fun u => Units.map φR.toMonoidHom (εM u)) (fun u => rfl)
    have he' : ∀ u x, e (twistedLatticeRep W εA R φR cc u x) = (M u).map φR *ᵥ e x := fun u x => by
      rw [← hrep R φR u x]
      exact he u x
    have hb : ∀ x, e (bcW W f0 φR hφ x) = fun k => φR (eA x k) := fun x => hn (bcO f0 φR hφ) (fun _ => rfl) x
    refine ⟨fun s x => e.injective ?_, fun u x => e.injective ?_, e, fun i γ x => he' (stabMap D _ (g i) γ) x, hb⟩
    · rw [hb, map_smul, map_smul, hb]
      funext k
      simp
    · rw [hb]
      refine Eq.trans ?_ (he' u (bcW W f0 φR hφ x)).symm
      rw [hb]
      funext k
      refine (congrArg (fun v : Fin d → f0.range => φR (v k)) (hA' u x)).trans ?_
      exact RingHom.map_mulVec φR (M u) (eA x) k
  have hSh := ArtinGalois.Fam.naturalShapiro_holds
  have hH := ArtinGalois.Fam.fMNatHN_holds
  letI : IsTotallyComplex D.K := ArtinGaloisProofs.ArithmeticGroupTypeFP.totCx D
  have hN : 0 < D.N := (Fact.out : B.p.Prime).pos
  obtain ⟨X, -⟩ := ArtinGaloisProofs.ArithmeticGroupTypeFP.geoGL' D.K D.N (LevelSubgroup D 0 cc) hN (ArtinGaloisProofs.ArithmeticGroupTypeFP.productLevel_isLevel D 0 cc)
    (ArtinGaloisProofs.ArithmeticGroupTypeFP.neat_of_torsionFreeLocalFactor D _ hTF)
  have hF : ∀ i : Fin r, ∃ (_ : IntegralDuality.FiniteFreeGroupRingResolution (arithmeticStabiliser D (LevelSubgroup D 0 cc) (g i)) PUnit) (nn : ℕ),
      ∀ (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N]
        (ρ : Representation Λ (arithmeticStabiliser D (LevelSubgroup D 0 cc) (g i)) N) (j : ℕ), nn < j →
        Subsingleton (groupCohomology (Rep.of ρ) j) := fun i => by
    obtain ⟨⟨Fr⟩, hcd⟩ := ArtinGaloisProofs.ArithmeticGroupTypeFP.fp_of_geo (LevelSubgroup D 0 cc) (g i) X
    exact ⟨Fr, _, hcd⟩
  choose Fr nn hcd using hF
  have := hloc
  obtain ⟨rkZ, dZ, hdd, hb, a1, b1, hh1, na1, nb1⟩ :=
    hH r (fun i => arithmeticStabiliser D (LevelSubgroup D 0 cc) (g i)) Fr nn hcd f0.range d ρA
  obtain ⟨a2, b2, hh2, n2⟩ := hSh B D (LevelSubgroup D 0 cc) r g hcov hdis
  let EA := ArtinGaloisProofs.NaturalModelProductMap.homotopyEquivOfIsoTrans (a1 _ (RingHom.id f0.range)) (b1 _ (RingHom.id f0.range)) (hh1 _ _)
    (ArtinGaloisProofs.NaturalModelProductMap.piIso fun i => ArtinGaloisProofs.NaturalModelProductMap.cochIso _ _ eA (heA i))
    (a2 _ _ (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc))
    (b2 _ _ (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc)) (hh2 _ _ _)
  refine ⟨rkZ, dZ, hdd, hb, EA.hom, EA.inv, ⟨EA.homotopyHomInvId⟩, ⟨EA.homotopyInvHomId⟩, ?_⟩
  intro R _ _ φR hφ
  obtain ⟨hsm, heq, e, he, hen⟩ := hR R φR hφ
  let ER := ArtinGaloisProofs.NaturalModelProductMap.homotopyEquivOfIsoTrans (a1 R φR) (b1 R φR) (hh1 _ _)
    (ArtinGaloisProofs.NaturalModelProductMap.piIso fun i => ArtinGaloisProofs.NaturalModelProductMap.cochIso _ _ e (he i)) (a2 _ _ (twistedLatticeRep W εA R φR cc))
    (b2 _ _ (twistedLatticeRep W εA R φR cc)) (hh2 _ _ _)
  refine ⟨ER.hom, ER.inv, ⟨ER.homotopyHomInvId⟩, ⟨ER.homotopyInvHomId⟩, ?_⟩
  have hN2 := n2 f0.range R _ _ (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc)
    (twistedLatticeRep W εA R φR cc) φR (AddMonoidHom.mk' (bcW W f0 φR hφ) (latticeBaseChange_add W f0 φR hφ)) hsm heq
  have hinv : ∀ y : Fin d → f0.range, e.symm (fun k => φR (y k)) = bcW W f0 φR hφ (eA.symm y) := by
    intro y
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, hen, LinearEquiv.apply_symm_apply]
  intro ΨA ΨR hΨ q v
  change (ER.inv.f q).hom ((ΨR.f q).hom ((ER.hom.f q).hom (fun k => φR (v k)))) =
    fun k => φR ((EA.inv.f q).hom ((ΨA.f q).hom ((EA.hom.f q).hom v)) k)
  have e1 : (ER.hom.f q).hom (fun k => φR (v k)) = ((a2 _ _ (twistedLatticeRep W εA R φR cc)).f q).hom
      (((ArtinGaloisProofs.NaturalModelProductMap.piIso fun i => ArtinGaloisProofs.NaturalModelProductMap.cochIso _ _ e (he i)).inv.f q).hom
        (((a1 R φR).f q).hom (fun k => φR (v k)))) := rfl
  have e2 : (EA.hom.f q).hom v = ((a2 _ _ (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc)).f q).hom
      (((ArtinGaloisProofs.NaturalModelProductMap.piIso fun i => ArtinGaloisProofs.NaturalModelProductMap.cochIso _ _ eA (heA i)).inv.f q).hom
        (((a1 _ (RingHom.id f0.range)).f q).hom v)) := rfl
  have e3 : ∀ y, (ER.inv.f q).hom y = ((b1 R φR).f q).hom
      (((ArtinGaloisProofs.NaturalModelProductMap.piIso fun i => ArtinGaloisProofs.NaturalModelProductMap.cochIso _ _ e (he i)).hom.f q).hom
      (((b2 _ _ (twistedLatticeRep W εA R φR cc)).f q).hom y)) := fun _ => rfl
  have e4 : ∀ y, (EA.inv.f q).hom y = ((b1 _ (RingHom.id f0.range)).f q).hom
      (((ArtinGaloisProofs.NaturalModelProductMap.piIso fun i => ArtinGaloisProofs.NaturalModelProductMap.cochIso _ _ eA (heA i)).hom.f q).hom
      (((b2 _ _ (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc)).f q).hom y)) := fun _ => rfl
  rw [e1, e2, e3, e4]
  have hw := hN2.1 q
    (((ArtinGaloisProofs.NaturalModelProductMap.piIso fun i => ArtinGaloisProofs.NaturalModelProductMap.cochIso _ _ eA (heA i)).inv.f q).hom
      (((a1 _ (RingHom.id f0.range)).f q).hom v))
    (((ArtinGaloisProofs.NaturalModelProductMap.piIso fun i => ArtinGaloisProofs.NaturalModelProductMap.cochIso _ _ e (he i)).inv.f q).hom
      (((a1 R φR).f q).hom (fun k => φR (v k))))
    (fun i σ => by
      show e.symm (((a1 R φR).f q).hom (fun k => φR (v k)) i σ) =
        bcW W f0 φR hφ (eA.symm (((a1 _ (RingHom.id f0.range)).f q).hom v i σ))
      rw [na1]
      exact hinv _)
  have hz := hΨ q _ _ (fun σ z => hw σ z)
  have hb2 := hN2.2 q _ _ (fun σ z => hz σ z)
  refine Eq.trans ?_ (nb1 R φR q _)
  congr 1
  funext i σ
  show e (((b2 _ _ (twistedLatticeRep W εA R φR cc)).f q).hom _ i σ) = _
  rw [hb2 i σ]
  exact hen _

end ArtinGaloisProofs.WeightModuleCoefficientChange
