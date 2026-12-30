import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.FiniteModelWithOperators
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.Operators
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.CohomologyIsomorphism
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.Fr
open ArtinGalois.Fam ArtinGaloisProofs.ModelOperatorsCoeffChange ArtinGaloisProofs.FiniteModelModuleStructure
open ArtinGalois.Fam.FiniteModelHeckeGalois (uOperatorChainMaps nOperatorChainMaps)
open DworkFamily.St (Ql)

def opIndex {B : ArtinGalois.Fam.Base} {D : Datum B} {n : ℕ} : FiniteModelOperatorIndex D n → FiniteModelOperatorIndex₂ D n
  | .inl a => .inl (a.1, a.2)
  | .inr (.inl p) => .inr (.inr (.inl (p.1.1, ⟨p.1.2, Nat.lt_succ_of_le p.2⟩)))
  | .inr (.inr p) => .inr (.inr (.inr (p.1.1, ⟨p.1.2, Nat.lt_succ_of_le p.2⟩)))

set_option maxHeartbeats 3200000 in
theorem naturalFiniteModelLeviOperators_of (hN : ArtinGalois.Fam.FiniteModelHeckeGalois.FiniteModelNaturality) (hO : ArtinGalois.Fam.FiniteModelHeckeGalois.OperatorsCoefficientChange₂) (hA : ArtinGalois.Fam.AdUniqEx) (hP : ArtinGalois.Fam.PermUniqEx) : ArtinGalois.Fam.NaturalFiniteModelLeviOperators := by
  intro hops hG hc hOF B D c W0 hyp226 hS n χ f hμ hm hL hev hn1 hn2 I hI hfin hcomp hopen πU hπU
  obtain ⟨c1, hc1⟩ := hN hops hG hc hOF B D c W0 hyp226 hS n χ f hμ hm hL hev hn1 hn2
  obtain ⟨c2, hc2⟩ := hO hops hG hc hOF hA hP B D c W0 hyp226 hS n χ f hμ hm hL hev hn1 hn2 I hI hfin hcomp hopen πU hπU
  refine ⟨max c1 c2, fun cc hcc o => ?_⟩
  obtain ⟨rkZ, dZ, hdd, hb, aA, bA, -, ⟨h2⟩, hR⟩ := hc1 cc (le_of_max_le_left hcc)
  obtain ⟨hu, opA, hopA, galA, hcx, -, -, hbc⟩ := hc2 cc (le_of_max_le_right hcc)
  clear hc1 hc2
  letI := imageRingAlgebra f
  refine ⟨rkZ, dZ, hdd, fun j => cm aA bA (uOperatorChainMaps opA j), fun k => cm aA bA (nOperatorChainMaps opA k), fun t => cm aA bA (cochainMapOfHom D (opA (opIndex t))),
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
    rintro x (y | y)
    · have hd := cm_comm aA bA h2 (key _ (fun x' => Eq.symm (key _ (fun x'' => hmap (hcx x'' (Sum.inr x'))) y)) x)
      rcases x with x | x <;> rcases y with y | y <;> exact hd
    · have hd := cm_comm aA bA h2 (key _ (fun x' => hmap (hcx x' (opIndex y))) x)
      rcases x with x | x <;> exact hd
  · intro m ψT ψU ψP ψM ok
    have hφ (o : c.O) : toLevelQuotient f I m ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O _ o := by rw [ArtinGaloisProofs.NaturalFiniteModelGluing.phm_rangeRestrict]; rfl
    have hε (u) : Units.map (toLevelQuotient f I m).toMonoidHom (Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = inverseNebentypus D c n (aI f I m) u := by
      apply Units.ext
      simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
      rw [ArtinGaloisProofs.NaturalFiniteModelGluing.phm_rangeRestrict]; rfl
    obtain ⟨a, b, ⟨g1⟩, ⟨g2⟩, nat⟩ := hR (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) (toLevelQuotient f I m) hφ (fun u => inverseNebentypus D c n (aI f I m) u) hε
    have op := (hbc (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) (toLevelQuotient f I m) hφ (fun u => inverseNebentypus D c n (aI f I m) u) hε (positiveMonoidAction D c W0 n (aI f I m))
      fun x => by unfold positiveMonoidAction; rw [ArtinGaloisProofs.NaturalFiniteModelGluing.phm_rangeRestrict]; rfl).1 ψT ψU ψP ψM ok
    have T := fun XA XR h => transfer (toLevelQuotient f I m) aA bA a b g2 XA XR (nat XA XR h)
    obtain ⟨hU, hN'⟩ := compat_uOperator (toLevelQuotient f I m) hφ _ op
    have tU := fun j i => (T _ _ (hU j)).some.homologyMap_eq i
    have tN := fun k i => (T _ _ (hN' hu k)).some.homologyMap_eq i
    have tT := fun t => T _ _ (coefficientChange_compatible_cochainMap (toLevelQuotient f I m) hφ _ (op (opIndex t)))
    have bij (i) : Function.Bijective (HomologicalComplex.homologyMap b i).hom :=
      ((HomotopyEquiv.mk b a g2 g1).toHomologyIso i).toLinearEquiv.bijective
    refine ⟨b, bij, tU, tN, fun t => ?_⟩
    have k := tT t
    rcases t with t | t | t <;> exact k
  · have hφ (o : c.O) : (chS f).range.subtype ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O (Ql B.p) o := hev.1.1 o
    obtain ⟨a, b, ⟨g1⟩, ⟨g2⟩, nat⟩ := hR (Ql B.p) (chS f).range.subtype hφ (invNebentypusAtPoint f) fun u => Units.ext rfl
    have op := (hbc (Ql B.p) (chS f).range.subtype hφ (invNebentypusAtPoint f) (fun u => Units.ext rfl) (monoidActionAtPoint W0 f) fun x => rfl).1
      o.T o.U o.P o.M ⟨o.hT, o.hU, o.hP, o.hM⟩
    have bij (i) : Function.Bijective (HomologicalComplex.homologyMap b i).hom :=
      ((HomotopyEquiv.mk b a g2 g1).toHomologyIso i).toLinearEquiv.bijective
    have T := fun XA XR h i => eG_hmapF_eq_homologyMap b bij _ _ _ i ((transfer (chS f).range.subtype aA bA a b g2 XA XR (nat XA XR h)).some.homologyMap_eq i)
    obtain ⟨hU, hN'⟩ := compat_uOperator (chS f).range.subtype hφ _ op
    have tT := fun t => T _ _ (coefficientChange_compatible_cochainMap (chS f).range.subtype hφ _ (op (opIndex t)))
    refine ⟨eG b bij, fun i => ⟨fun j z => (T _ _ (hU j) i z).trans ?_, fun k z => (T _ _ (hN' hu k) i z).trans ?_,
      fun w j => tT (.inl (w, j)) i, fun p => tT (.inr (.inl p)) i, fun p => tT (.inr (.inr p)) i⟩⟩
    · cases j <;> rfl
    · rcases k with ⟨w, a⟩ | ⟨w, a⟩
      all_goals
        simp only [NOperatorOverRing, Nop, HomologicalComplex.homologyMap_sub, ArtinGaloisProofs.FiniteModelModuleStructure.homologyMap_smul_end,
          HomologicalComplex.homologyMap_id, ModuleCat.hom_sub, ModuleCat.hom_smul, ModuleCat.hom_id]
        try rfl

end ArtinSoluble.X.Fr
