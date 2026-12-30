import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.OperatorsOverCoefficientRings
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.LeftHomology
import Gln.ArtinConjecture.GaloisFields.Families.ModelReduction.Gluing
import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.Gluing
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelModuleStructure
open ArtinGalois.Fam
open ArtinGalois.Fam.FiniteModelHeckeGalois
open DworkFamily.St (Ql)

section base
variable {A R : Type} [CommRing A] [CommRing R] {rkZ : ℕ → ℕ}
  {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A} {hdd : ∀ i, dZ (i + 1) * dZ i = 0} {φ : A →+* R}
  {X : CochainComplex (ModuleCat R) ℕ} (G : X ⟶ BaseChangedMatrixComplex dZ hdd φ)
  (hG : ∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom)

def eG (i : ℕ) : MatrixComplexCohomology (fun i => (dZ i).map φ) i ≃ₗ[R] X.homology i :=
  (ArtinGaloisProofs.FiniteModelGluing.hmE i).trans (LinearEquiv.ofBijective (HomologicalComplex.homologyMap G i).hom (hG i)).symm

theorem baseChangedChainMap_apply (u : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A) (hu : IsCM dZ dZ u) (i : ℕ) (x : Fin (rkZ i) → R) :
    ((BaseChangedMatrixComplexHom dZ hdd φ u hu).f i).hom x = (u i).map φ *ᵥ x := by
  simp [BaseChangedMatrixComplexHom, toCCHom]
  rfl

theorem eG_hmapF_eq_homologyMap (u : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A) (hu : IsCM dZ dZ u) (op : X ⟶ X) (i : ℕ)
    (hc : HomologicalComplex.homologyMap (op ≫ G) i = HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd φ u hu) i)
    (z : MatrixComplexCohomology (fun i => (dZ i).map φ) i) :
    eG G hG i (cohomologyMapOfChainMap (hu.map φ) i z) = (HomologicalComplex.homologyMap op i).hom (eG G hG i z) := by
  apply (hG i).1
  have h1 := congrArg (fun g => g.hom (eG G hG i z)) hc
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h1
  refine Eq.trans ?_ h1.symm
  have dd : ∀ i, (dZ (i + 1)).map φ * (dZ i).map φ = 0 := fun i => by
    rw [← Matrix.map_mul, hdd i, Matrix.map_zero _ (map_zero φ)]
  have ha : ∀ y, (HomologicalComplex.homologyMap G i).hom (eG G hG i y) =
      (ArtinGaloisProofs.FiniteModelGluing.hmE (dd := dd) i : MatrixComplexCohomology (fun i => (dZ i).map φ) i ≃ₗ[R] _) y := fun y =>
    LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (HomologicalComplex.homologyMap G i).hom (hG i)) _
  rw [ha, ha]
  exact (ArtinGaloisProofs.FiniteModelGluing.hmE_nat (BaseChangedMatrixComplexHom dZ hdd φ u hu) (fun i => (u i).map φ) (hu.map φ) (baseChangedChainMap_apply u hu) i z).symm
theorem homologyMap_smul_end (φ : X ⟶ X) (a : R) (i : ℕ) :
    HomologicalComplex.homologyMap (a • φ) i = a • HomologicalComplex.homologyMap φ i :=
  ShortComplex.homologyMap_smul (φ := (HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℕ) i).map φ) a
end base

set_option maxHeartbeats 800000 in
theorem fMModG_of (hO : FiniteModelOperatorsGalois) : NaturalFiniteModelGalois := by
  unfold NaturalFiniteModelGalois
  intro h1 h2 h3 h4 h5 h6 B D c W0 hN hS n χ f hμ hm hL hEv hn1 hu I hI hfin hcpl hop πU hπ
  obtain ⟨c1, hc1⟩ := hO h1 h2 h3 h4 h5 h6 B D c W0 hN hS n χ f hμ hm hL hEv hn1 hu I hI hfin hcpl hop πU hπ
  refine ⟨c1, fun cc hcc o => ?_⟩
  obtain ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hb, hh, hp, hR⟩ := hc1 cc hcc
  refine ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, ArtinGaloisProofs.RationalComparisonGluing.finite_iota D n, ArtinGaloisProofs.RationalComparisonGluing.finite_kap D n, hb, hh, hp,
    ?_, ?_⟩
  · intro m ψT ψH ψU ψP ψM ψG hpsi
    obtain ⟨hok, hH, hΓ⟩ := hpsi
    obtain ⟨G, hG, hT, hGH, hGG⟩ := hR (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) (toLevelQuotient f I m) (fun o => by rw [ArtinGaloisProofs.NaturalFiniteModelGluing.phm_rangeRestrict]; rfl)
      (fun u => inverseNebentypus D c n (aI f I m) u)
      (fun u => by
        apply Units.ext
        simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
        rw [ArtinGaloisProofs.NaturalFiniteModelGluing.phm_rangeRestrict]; rfl)
      (positiveMonoidAction D c W0 n (aI f I m))
      (fun x => by unfold positiveMonoidAction; rw [ArtinGaloisProofs.NaturalFiniteModelGluing.phm_rangeRestrict]; rfl)
    obtain ⟨hU, hNn, hTT⟩ := hT ψT ψU ψP ψM hok
    refine ⟨G, hG, hU, hNn, ?_⟩
    rintro ((⟨w, j⟩ | h) | ⟨γ, hγ, hγ'⟩)
    · exact hTT w j
    · exact hGH h (ψH h) (hH h)
    · exact hGG γ hγ hγ' (ψG γ hγ') (hΓ γ hγ hγ')
  · obtain ⟨G, hG, hT, hGH, hGG⟩ := hR (Ql B.p) (chS f).range.subtype (fun o => hEv.1.1 o)
      (invNebentypusAtPoint f) (fun u => Units.ext rfl) (monoidActionAtPoint W0 f) (fun x => rfl)
    obtain ⟨hU, hNn, hTT⟩ := hT o.T o.U o.P o.M ⟨o.hT, o.hU, o.hP, o.hM⟩
    refine ⟨eG G hG, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j z
      refine (eG_hmapF_eq_homologyMap G hG _ (huZ j) _ i (hU j i) z).trans ?_
      cases j <;> rfl
    · intro k z
      refine (eG_hmapF_eq_homologyMap G hG _ (hnZ k) _ i (hNn k i) z).trans ?_
      rcases k with ⟨w, a⟩ | ⟨w, a⟩
      all_goals
        simp only [NOperatorOverRing, Nop, HomologicalComplex.homologyMap_sub, homologyMap_smul_end,
          HomologicalComplex.homologyMap_id, ModuleCat.hom_sub, ModuleCat.hom_smul, ModuleCat.hom_id]
        try rfl
    · intro w j z
      obtain ⟨h⟩ := hTT w j
      exact eG_hmapF_eq_homologyMap G hG _ _ _ i (h.homologyMap_eq i) z
    · intro hh ψ hψ z
      obtain ⟨h⟩ := hGH hh ψ hψ
      exact eG_hmapF_eq_homologyMap G hG _ _ _ i (h.homologyMap_eq i) z
    · intro γ hγ hγ' φ hφ z
      obtain ⟨h⟩ := hGG γ hγ hγ' φ hφ
      exact eG_hmapF_eq_homologyMap G hG _ _ _ i (h.homologyMap_eq i) z
end ArtinGaloisProofs.FiniteModelModuleStructure

theorem ArtinGalois.Fam.FiniteModelHeckeGalois.naturalFiniteModelOfOperators_holds : ArtinGalois.Fam.FiniteModelHeckeGalois.NaturalFiniteModelOfOperators := by
  unfold ArtinGalois.Fam.FiniteModelHeckeGalois.NaturalFiniteModelOfOperators
  exact ArtinGaloisProofs.FiniteModelModuleStructure.fMModG_of
