import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.CoefficientAlgebra
import Gln.ArtinConjecture.GaloisFields.Families.ModelOperators.Homotopies
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightModuleCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 1600000 in
theorem assemble (hN : TwistedWeightFreeModel) (hP : TwistedWeightHeckeOperators) : NaturalFiniteCochainModel := by
  unfold NaturalFiniteCochainModel
  intro hO hG hF hOF B D c W0 C hOK hS χ f0 hδ hr hEv hle hun I hI hfin hcomp W ε εA cc U Uw hD πU hπ
  obtain ⟨rkZ, dZ, hdd, hbd, aA, bA, ⟨hab⟩, ⟨hba⟩, natR⟩ :=
    hN hO hG hF hOF B D c W0 C hOK hS χ f0 hδ hr hEv hle hun I hI hfin hcomp W ε εA cc U Uw hD
  obtain ⟨opA, hcomm, bcR⟩ :=
    hP hO hG hF hOF B D c W0 C hOK hS χ f0 hδ hr hEv hle hun I hI hfin hcomp W ε εA cc U Uw hD πU hπ
  letI := rangeCoefficientAlgebra f0
  let PA : (PlaceOutsideLevel D 0 × Fin D.N) ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} →
      (LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc) ⟶
        LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc)) :=
    fun x => cochainMapOfHom D (opA x)
  let M : (PlaceOutsideLevel D 0 × Fin D.N) ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range :=
    fun x => ArtinGaloisProofs.ModelChainMapMatrices.mOf (aA ≫ PA x ≫ bA)
  let ix : ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ Empty) ⊕ (PlaceOutsideLevel D 0 × Fin D.N) →
      (PlaceOutsideLevel D 0 × Fin D.N) ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} :=
    fun z => Sum.elim (Sum.elim Sum.inr (fun e => e.elim)) Sum.inl z
  refine ⟨rkZ, dZ, hdd, fun j => M (Sum.inr j), fun t => M (Sum.inl t), fun j => ArtinGaloisProofs.ModelChainMapMatrices.isCM_mOf_hom _,
    fun t => ArtinGaloisProofs.ModelChainMapMatrices.isCM_mOf_hom _, hbd, ?_, ?_⟩
  · intro x y
    have e : ∀ z, Sum.elim (Sum.elim (fun j => M (Sum.inr j)) (fun e => e.elim)) (fun t => M (Sum.inl t)) z =
        M (ix z) := by
      rintro ((j | e) | t)
      · rfl
      · exact e.elim
      · rfl
    simp only [e]
    have hc : ∀ x y, PA x ≫ PA y = PA y ≫ PA x := fun x y => by
      show cochainMapOfHom D (opA x) ≫ cochainMapOfHom D (opA y) = cochainMapOfHom D (opA y) ≫ cochainMapOfHom D (opA x)
      have h := congrArg (groupCohomology.cochainsFunctor f0.range (GL (Fin D.N) D.K)).map (hcomm x y)
      rw [Functor.map_comp, Functor.map_comp] at h
      exact h
    have H : Homotopy ((aA ≫ PA (ix y) ≫ bA) ≫ (aA ≫ PA (ix x) ≫ bA))
        ((aA ≫ PA (ix x) ≫ bA) ≫ (aA ≫ PA (ix y) ≫ bA)) :=
      (ArtinGaloisProofs.ModelChainMapMatrices.kH aA bA hba (PA (ix y)) (PA (ix x))).trans ((Homotopy.ofEq (by rw [hc (ix y) (ix x)])).trans
        (ArtinGaloisProofs.ModelChainMapMatrices.kH aA bA hba (PA (ix x)) (PA (ix y))).symm)
    have h := ArtinGaloisProofs.ModelChainMapMatrices.chainHomotopic_mOf_of_homotopy _ _ H
    have e1 : ArtinGaloisProofs.ModelChainMapMatrices.mOf ((aA ≫ PA (ix y) ≫ bA) ≫ (aA ≫ PA (ix x) ≫ bA)) = fun i => M (ix x) i * M (ix y) i :=
      funext fun i => ArtinGaloisProofs.ModelChainMapMatrices.mOf_comp _ _ i
    have e2 : ArtinGaloisProofs.ModelChainMapMatrices.mOf ((aA ≫ PA (ix x) ≫ bA) ≫ (aA ≫ PA (ix y) ≫ bA)) = fun i => M (ix y) i * M (ix x) i :=
      funext fun i => ArtinGaloisProofs.ModelChainMapMatrices.mOf_comp _ _ i
    rw [e1, e2] at h
    exact h
  · intro R _ _ φR hφ ψT ψU hok
    obtain ⟨a, b, ⟨hab'⟩, ⟨hba'⟩, nat⟩ := natR R φR hφ
    obtain ⟨bT, bU⟩ := bcR R φR hφ ψT ψU hok
    have keyU : ∀ j, a ≫ cochainMapOfHom D (ψU j) ≫ b = BaseChangedMatrixComplexHom dZ hdd φR (M (Sum.inr j)) (ArtinGaloisProofs.ModelChainMapMatrices.isCM_mOf_hom _) := fun j =>
      ArtinGaloisProofs.ModelChainMapMatrices.mOf_nat φR (aA ≫ PA (Sum.inr j) ≫ bA) (a ≫ cochainMapOfHom D (ψU j) ≫ b)
        (nat (PA (Sum.inr j)) (cochainMapOfHom D (ψU j)) (fun q y' y h σ => bU j _ _ (h σ)))
    have keyT : ∀ t, a ≫ cochainMapOfHom D (ψT t.1 t.2) ≫ b = BaseChangedMatrixComplexHom dZ hdd φR (M (Sum.inl t)) (ArtinGaloisProofs.ModelChainMapMatrices.isCM_mOf_hom _) := fun t =>
      ArtinGaloisProofs.ModelChainMapMatrices.mOf_nat φR (aA ≫ PA (Sum.inl t) ≫ bA) (a ≫ cochainMapOfHom D (ψT t.1 t.2) ≫ b)
        (nat (PA (Sum.inl t)) (cochainMapOfHom D (ψT t.1 t.2)) (fun q y' y h σ => bT t _ _ (h σ)))
    refine ⟨b, ArtinGaloisProofs.ModelChainMapMatrices.bij_of a b hab' hba', fun j i => ?_, fun t => ⟨?_⟩⟩
    · exact ((ArtinGaloisProofs.ModelChainMapMatrices.homotopyConj a b hba' (cochainMapOfHom D (ψU j))).homologyMap_eq i).trans (by rw [keyU j])
    · exact (ArtinGaloisProofs.ModelChainMapMatrices.homotopyConj a b hba' (cochainMapOfHom D (ψT t.1 t.2))).trans (Homotopy.ofEq (by rw [keyT t]))

end ArtinGaloisProofs.WeightModuleCoefficientChange
