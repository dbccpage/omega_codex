import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.FiniteModelWithOperators
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.Operators
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.CohomologyIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.Naturality
import Gln.ArtinConjecture.GaloisFields.Families.OperatorsBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.AdelicExtension
import Gln.ArtinConjecture.GaloisFields.Families.FactorPermutation.Main
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelIndexing
open ArtinGalois.Fam
open ArtinGalois.Fam.FiniteModelHeckeGalois (uOperatorChainMaps nOperatorChainMaps FiniteModelNaturality OperatorsCoefficientChange₂)
open ArtinGaloisProofs.ModelOperatorsCoeffChange (cm cm_cm cm_comm transfer Compat compat_uOperator coefficientChange_compatible_cochainMap)
open DworkFamily.St (Ql)

def idx {B : Base} {D : Datum B} {n : ℕ} : FiniteModelOperatorIndex D n → FiniteModelOperatorIndex₂ D n
  | Sum.inl a => Sum.inl a
  | Sum.inr (Sum.inl p) => Sum.inr (Sum.inr (Sum.inl (p.1.1, ⟨p.1.2, Nat.lt_succ_of_le p.2⟩)))
  | Sum.inr (Sum.inr p) => Sum.inr (Sum.inr (Sum.inr (p.1.1, ⟨p.1.2, Nat.lt_succ_of_le p.2⟩)))

set_option maxHeartbeats 800000 in
theorem main : NaturalFiniteModelLeviOperators := by
  unfold NaturalFiniteModelLeviOperators
  intro h1 h2 h3 h4 B D c W0 hN hS n χ f hμ hm hL hEv hn1 hu I hI hfin hcpl hop πU hπ
  obtain ⟨c1, hc1⟩ := ArtinGalois.Fam.FiniteModelHeckeGalois.hecke_galois_model_naturality_holds h1 h2 h3 h4 B D c W0 hN hS n χ f hμ hm hL hEv hn1 hu
  obtain ⟨c2, hc2⟩ := ArtinGalois.Fam.FiniteModelHeckeGalois.operators_baseChange_holds h1 h2 h3 h4 ArtinGalois.Fam.adUniqEx_holds ArtinGalois.Fam.permUniqEx_holds
    B D c W0 hN hS n χ f hμ hm hL hEv hn1 hu I hI hfin hcpl hop πU hπ
  refine ⟨max c1 c2, fun cc hcc o => ?_⟩
  obtain ⟨rkZ, dZ, hdd, hb, aA, bA, ⟨g1A⟩, ⟨g2A⟩, hR⟩ := hc1 cc (le_trans (le_max_left _ _) hcc)
  obtain ⟨hunit, opA, hopA, galA, hcx, -, -, hbc⟩ := hc2 cc (le_trans (le_max_right _ _) hcc)
  letI := imageRingAlgebra f
  let tZ : FiniteModelOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range :=
    fun t => cm aA bA (cochainMapOfHom D (opA (idx t)))
  have fib : ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
      (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
      (ε : FiniteAdelicGL₁₁ D → Rˣ),
      (∀ u, Units.map φR.toMonoidHom (Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
      ∀ mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R,
      (∀ x, mact x = φR ((chS f).rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) R 1 (pPart D x)) →
      ∃ G : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ BaseChangedMatrixComplex dZ hdd φR,
        (∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom) ∧
        ∀ (ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
          (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
          (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)),
          HasOperatorPropertiesOverRing W0 πU cc ε mact ψT ψU ψP ψM →
          (∀ j i, HomologicalComplex.homologyMap (UOperatorOverRing ψU ψP j ≫ G) i =
            HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (cm aA bA (uOperatorChainMaps opA j)) (cm_cm aA bA _)) i) ∧
          (∀ k i, HomologicalComplex.homologyMap (NOperatorOverRing ψP ψM k ≫ G) i =
            HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (cm aA bA (nOperatorChainMaps opA k)) (cm_cm aA bA _)) i) ∧
          ∀ t, Nonempty (Homotopy (cochainMapOfHom D (opOf ψT ψU ψP ψM (idx t)) ≫ G)
            (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (tZ t) (cm_cm aA bA _))) := by
    intro R _ _ φR hφ ε hε mact hmact
    obtain ⟨a, b, ⟨g1⟩, ⟨g2⟩, hnat⟩ := hR R φR hφ ε hε
    have hop := (hbc R φR hφ ε hε mact hmact).1
    have T : ∀ {XR XA}, Compat φR hφ ε XR XA →
        Nonempty (Homotopy (XR ≫ b) (b ≫ BaseChangedMatrixComplexHom dZ hdd φR (cm aA bA XA) (cm_cm aA bA XA))) := fun {XR XA} h =>
      transfer φR aA bA a b g2 XA XR (hnat XA XR h)
    refine ⟨b, fun i => ?_, ?_⟩
    · exact (ConcreteCategory.isIso_iff_bijective _).mp
        (inferInstanceAs (IsIso ((HomotopyEquiv.mk b a g2 g1).toHomologyIso i).hom))
    · intro ψT ψU ψP ψM hψ
      obtain ⟨hU, hN'⟩ := compat_uOperator φR hφ ε (hop ψT ψU ψP ψM hψ)
      refine ⟨fun j i => ?_, fun k i => ?_, fun t => ?_⟩
      · obtain ⟨k⟩ := T (hU j)
        exact k.homologyMap_eq i
      · obtain ⟨k'⟩ := T (hN' hunit k)
        exact k'.homologyMap_eq i
      · exact T (coefficientChange_compatible_cochainMap φR hφ ε (hop ψT ψU ψP ψM hψ (idx t)))
  refine ⟨rkZ, dZ, hdd, fun j => cm aA bA (uOperatorChainMaps opA j), fun k => cm aA bA (nOperatorChainMaps opA k), tZ,
    fun j => cm_cm aA bA _, fun k => cm_cm aA bA _, fun t => cm_cm aA bA _, hb, ?_, ?_, ?_⟩
  · let Comm : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))) →
      (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))) → Prop := fun X Y => X ≫ Y = Y ≫ X
    have hmap : ∀ {u v : TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)},
        u ≫ v = v ≫ u → Comm (cochainMapOfHom D u) (cochainMapOfHom D v) := fun {u v} h => by
      show cochainMapOfHom D u ≫ cochainMapOfHom D v = cochainMapOfHom D v ≫ cochainMapOfHom D u
      exact ((groupCohomology.cochainsFunctor _ _).map_comp u v).symm.trans
        ((congrArg (groupCohomology.cochainsFunctor _ _).map h).trans ((groupCohomology.cochainsFunctor _ _).map_comp v u))
    have hsub : ∀ {X Y Z}, Comm X Z → Comm Y Z → Comm (X - Y) Z := fun {X Y Z} h h' => by
      show (X - Y) ≫ Z = Z ≫ (X - Y)
      rw [Preadditive.sub_comp, Preadditive.comp_sub, h, h']
    have hsmul : ∀ {X Z} (r : (chS f).range), Comm X Z → Comm (r • X) Z := fun {X Z} r h => by
      show (r • X) ≫ Z = Z ≫ (r • X)
      rw [Linear.smul_comp, Linear.comp_smul, h]
    have hid : ∀ {Z}, Comm (𝟙 _) Z := fun {Z} => (Category.id_comp Z).trans (Category.comp_id Z).symm
    have hb' : B.b + 1 < B.b + 2 := by omega
    have key : ∀ Z, (∀ x, Comm (cochainMapOfHom D (opA (Sum.inr x))) Z) →
        ∀ x : InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n, Comm (Sum.elim (fun j => uOperatorChainMaps opA j) (fun k => nOperatorChainMaps opA k) x) Z := by
      intro Z hZ
      rintro ((w | w) | (⟨w, i⟩ | ⟨w, i⟩))
      · exact hZ (Sum.inl w)
      · simp only [Sum.elim_inl, uOperatorChainMaps, UOperatorOverRing, dif_pos hb']
        exact hZ _
      · simp only [Sum.elim_inr, nOperatorChainMaps, NOperatorOverRing, dif_pos i.2, Fin.eta]
        exact hsub (hsmul _ (hZ _)) (hsmul _ hid)
      · simp only [Sum.elim_inr, nOperatorChainMaps, NOperatorOverRing, dif_pos i.2, dif_pos hb', Fin.eta]
        exact hsub (hsmul _ (hZ _)) (hsmul _ (hZ _))
    intro x y
    have hxy : Comm (Sum.elim (fun j => uOperatorChainMaps opA j) (fun k => nOperatorChainMaps opA k) x)
        (Sum.elim (Sum.elim (fun j => uOperatorChainMaps opA j) (fun k => nOperatorChainMaps opA k)) (fun t => cochainMapOfHom D (opA (idx t))) y) := by
      rcases y with y | t
      · exact key _ (fun x' => Eq.symm (key _ (fun x'' => hmap (hcx x'' (Sum.inr x'))) y)) x
      · exact key _ (fun x' => hmap (hcx x' (idx t))) x
    have hd := cm_comm aA bA g2A hxy
    rcases x with x | x <;> rcases y with (y | y) | y <;> exact hd
  · intro m ψT ψU ψP ψM hpsi
    obtain ⟨G, hG, hT⟩ := fib (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) (toLevelQuotient f I m) (fun o => by rw [ArtinGaloisProofs.NaturalFiniteModelGluing.phm_rangeRestrict]; rfl)
      (fun u => inverseNebentypus D c n (aI f I m) u)
      (fun u => by
        apply Units.ext
        simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
        rw [ArtinGaloisProofs.NaturalFiniteModelGluing.phm_rangeRestrict]; rfl)
      (positiveMonoidAction D c W0 n (aI f I m))
      (fun x => by unfold positiveMonoidAction; rw [ArtinGaloisProofs.NaturalFiniteModelGluing.phm_rangeRestrict]; rfl)
    obtain ⟨hU, hNn, hTT⟩ := hT ψT ψU ψP ψM hpsi
    refine ⟨G, hG, hU, hNn, fun t => ?_⟩
    rcases t with ⟨w, j⟩ | p | p
    · exact hTT (Sum.inl (w, j))
    · exact hTT (Sum.inr (Sum.inl p))
    · exact hTT (Sum.inr (Sum.inr p))
  · obtain ⟨G, hG, hT⟩ := fib (Ql B.p) (chS f).range.subtype (fun o => hEv.1.1 o)
      (invNebentypusAtPoint f) (fun u => Units.ext rfl) (monoidActionAtPoint W0 f) (fun x => rfl)
    obtain ⟨hU, hNn, hTT⟩ := hT o.T o.U o.P o.M ⟨o.hT, o.hU, o.hP, o.hM⟩
    refine ⟨ArtinGaloisProofs.FiniteModelModuleStructure.eG G hG, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j z
      refine (ArtinGaloisProofs.FiniteModelModuleStructure.eG_hmapF_eq_homologyMap G hG _ _ _ i (hU j i) z).trans ?_
      cases j <;> rfl
    · intro k z
      refine (ArtinGaloisProofs.FiniteModelModuleStructure.eG_hmapF_eq_homologyMap G hG _ _ _ i (hNn k i) z).trans ?_
      rcases k with ⟨w, a⟩ | ⟨w, a⟩
      all_goals
        simp only [NOperatorOverRing, Nop, HomologicalComplex.homologyMap_sub, ArtinGaloisProofs.FiniteModelModuleStructure.homologyMap_smul_end,
          HomologicalComplex.homologyMap_id, ModuleCat.hom_sub, ModuleCat.hom_smul, ModuleCat.hom_id]
        try rfl
    · intro w j z
      obtain ⟨h⟩ := hTT (Sum.inl (w, j))
      exact ArtinGaloisProofs.FiniteModelModuleStructure.eG_hmapF_eq_homologyMap G hG _ _ _ i (h.homologyMap_eq i) z
    · intro p z
      obtain ⟨h⟩ := hTT (Sum.inr (Sum.inl p))
      exact ArtinGaloisProofs.FiniteModelModuleStructure.eG_hmapF_eq_homologyMap G hG _ _ _ i (h.homologyMap_eq i) z
    · intro p z
      obtain ⟨h⟩ := hTT (Sum.inr (Sum.inr p))
      exact ArtinGaloisProofs.FiniteModelModuleStructure.eG_hmapF_eq_homologyMap G hG _ _ _ i (h.homologyMap_eq i) z
end ArtinGaloisProofs.FiniteModelIndexing

theorem ArtinGalois.Fam.fMModL_holds : ArtinGalois.Fam.NaturalFiniteModelLeviOperators := ArtinGaloisProofs.FiniteModelIndexing.main
