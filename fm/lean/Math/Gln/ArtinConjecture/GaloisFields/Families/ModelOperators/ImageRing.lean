import Gln.ArtinConjecture.GaloisFields.Families.ModelOperators.CohomologyTransport
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelOperatorEquivalence
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem ZH_f_hom_apply {R A : Type} [CommRing R] [CommRing A] {rkZ : ℕ → ℕ}
    (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A) (hdd : ∀ i, dZ (i + 1) * dZ i = 0) (φ : A →+* R)
    (t : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A) (ht : IsCM dZ dZ t) (i : ℕ) (x : Fin (rkZ i) → R) :
    ((BaseChangedMatrixComplexHom dZ hdd φ t ht).f i).hom x = (t i).map φ *ᵥ x := by
  simp [BaseChangedMatrixComplexHom, toCCHom]
  rfl

theorem homologyMap_smul_eq {K : Type} [CommRing K] {X Y : CochainComplex (ModuleCat K) ℕ} (a : K) (φ : X ⟶ Y) (i : ℕ) :
    HomologicalComplex.homologyMap (a • φ) i = a • HomologicalComplex.homologyMap φ i := by
  have h : (HomologicalComplex.shortComplexFunctor (ModuleCat K) (ComplexShape.up ℕ) i).map (a • φ) =
      a • (HomologicalComplex.shortComplexFunctor (ModuleCat K) (ComplexShape.up ℕ) i).map φ := by
    ext <;> rfl
  unfold HomologicalComplex.homologyMap
  rw [h]
  exact ShortComplex.homologyMap_smul _ _

set_option maxHeartbeats 800000 in
theorem fMOpsA_of (h : FiniteModelOperatorsOverRing) : FiniteModelOperators := by
  unfold FiniteModelOperators
  intro hops hG hc hOF B D c W0 C hN hS hC n χ f φ hμ hm hL hcusp hsph hev hn1 hn2 I hI hfin hcomp hopen πU hπU
  obtain ⟨c1, hc1⟩ := h hops hG hc hOF B D c W0 C hN hS hC n χ f φ hμ hm hL hcusp hsph hev hn1 hn2 I hI hfin hcomp
    hopen πU hπU
  refine ⟨c1, fun cc hcc o => ?_⟩
  obtain ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hb, hh, hR⟩ := hc1 cc hcc
  refine ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hb, hh, hR, ?_⟩
  have hO : ∀ o : c.O, (chS f).range.subtype ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) =
      algebraMap c.O (Ql B.p) o := fun o => hev.1.1.1 o
  have hneb : ∀ u, Units.map (chS f).range.subtype.toMonoidHom
      (Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = invNebentypusAtPoint f u := fun u => Units.ext rfl
  obtain ⟨G, hbij, hU, hNo, hT⟩ := hR (Ql B.p) (chS f).range.subtype hO (fun u => invNebentypusAtPoint f u) hneb (monoidActionAtPoint W0 f)
    (fun x => rfl) o.T o.U o.P o.M ⟨o.hT, o.hU, o.hP, o.hM⟩
  refine ⟨fun i => eqv G i (hbij i), fun i => ⟨fun j z => ?_, fun k z => ?_, fun w j z => ?_⟩⟩
  · beta_reduce
    refine (eqv_nat G i (hbij i) (UOperatorOverRing o.U o.P j) _ ((huZ j).map (chS f).range.subtype)
      (BaseChangedMatrixComplexHom dZ hdd (chS f).range.subtype (uZ j) (huZ j)) (ZH_f_hom_apply _ _ _ _ _) (hU j i) z).trans ?_
    cases j <;> rfl
  · beta_reduce
    refine (eqv_nat G i (hbij i) (NOperatorOverRing o.P o.M k) _ ((hnZ k).map (chS f).range.subtype)
      (BaseChangedMatrixComplexHom dZ hdd (chS f).range.subtype (nZ k) (hnZ k)) (ZH_f_hom_apply _ _ _ _ _) (hNo k i) z).trans ?_
    clear hR hh hU hT hNo hO hneb hb hI hcomp hfin hopen hc1 h hn1 hn2 hev
    rcases k with ⟨w, j⟩ | ⟨w, j⟩
    · simp only [NOperatorOverRing, Nop, cohomologyEndomorphism, HomologicalComplex.homologyMap_sub, homologyMap_smul_eq, HomologicalComplex.homologyMap_id,
        ModuleCat.hom_sub, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, Module.End.one_apply]
      rfl
    · simp only [NOperatorOverRing, Nop, cohomologyEndomorphism, HomologicalComplex.homologyMap_sub, homologyMap_smul_eq,
        ModuleCat.hom_sub, ModuleCat.hom_smul, LinearMap.sub_apply, LinearMap.smul_apply]
      rfl
  · beta_reduce
    refine (eqv_nat G i (hbij i) (cochainMapOfHom D (o.T w j)) _ ((htZ (w, j)).map (chS f).range.subtype)
      (BaseChangedMatrixComplexHom dZ hdd (chS f).range.subtype (tZ (w, j)) (htZ (w, j))) (ZH_f_hom_apply _ _ _ _ _)
      ((hT (w, j)).some.homologyMap_eq i) z).trans ?_
    rfl

end ArtinGaloisProofs.ModelOperatorEquivalence

theorem ArtinGalois.Fam.finiteModelOperatorsOfRing_holds : ArtinGalois.Fam.FiniteModelOperatorsOfRing := by
  unfold ArtinGalois.Fam.FiniteModelOperatorsOfRing
  exact ArtinGaloisProofs.ModelOperatorEquivalence.fMOpsA_of
