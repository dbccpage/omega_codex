import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.DoubleCosetExpansion
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelInclusionWeight
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem lev_step {B : Base} {D : Datum B} {c : Coef B} {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {W : LowestWeightDataChoice D (lamOf χ)}
    {ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ} {εA : FiniteAdelicGL₁₁ D → f0.rangeˣ} {cc c' : ℕ} {R : Type} [CommRing R] [Algebra c.O R]
    {φR : f0.range →+* R} (hc : cc ≤ c') (h1 : 1 ≤ c')
    (H : TwIsAct (WeylModuleLattice (CoeffIntegerSubring c) W) (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1))
    (hval : ∀ u, ((εA u : f0.range) : Ql B.p) = (ε u : Ql B.p)) (hneb : ArtinGaloisProofs.NebentypusWeightOperators.IsNebentypusCompatible χ f0 εA cc)
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (hπ : ∀ w, IsUnif (D := D) (πU w))
    {ψT : PlaceOutsideLevel D 0 → Fin D.N → (FuR D (LevelSubgroup D 0 c') (twistedLatticeRep W εA R φR c') ⟶ FuR D (LevelSubgroup D 0 c') (twistedLatticeRep W εA R φR c'))}
    {ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} →
      (FuR D (LevelSubgroup D 0 c') (twistedLatticeRep W εA R φR c') ⟶ FuR D (LevelSubgroup D 0 c') (twistedLatticeRep W εA R φR c'))}
    (hψ : IsHeckeOpsTwistedLattice W εA R φR c' πU ψT ψU)
    {ψT' : PlaceOutsideLevel D 0 → Fin D.N → (FuR D (LevelSubgroup D 0 (c' + 1)) (twistedLatticeRep W εA R φR (c' + 1)) ⟶
      FuR D (LevelSubgroup D 0 (c' + 1)) (twistedLatticeRep W εA R φR (c' + 1)))}
    {ψU' : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D 0 (c' + 1)) (twistedLatticeRep W εA R φR (c' + 1)) ⟶
      FuR D (LevelSubgroup D 0 (c' + 1)) (twistedLatticeRep W εA R φR (c' + 1)))}
    (hψ' : IsHeckeOpsTwistedLattice W εA R φR (c' + 1) πU ψT' ψU') :
    ∃ (ι : LevelCochainComplex₃ D (LevelSubgroup D 0 c') (twistedLatticeRep W εA R φR c') ⟶ LevelCochainComplex₃ D (LevelSubgroup D 0 (c' + 1)) (twistedLatticeRep W εA R φR (c' + 1)))
      (ρ : LevelCochainComplex₃ D (LevelSubgroup D 0 (c' + 1)) (twistedLatticeRep W εA R φR (c' + 1)) ⟶ LevelCochainComplex₃ D (LevelSubgroup D 0 c') (twistedLatticeRep W εA R φR c'))
      (l l' : List {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}),
      ι ≫ ρ = l.foldr (fun w g => cochainMapOfHom D (ψU w) ≫ g) (𝟙 _) ∧
      ρ ≫ ι = l'.foldr (fun w g => cochainMapOfHom D (ψU' w) ≫ g) (𝟙 _) ∧
      (∀ w i, cochainMapOfHom D (ψT w i) ≫ ι = ι ≫ cochainMapOfHom D (ψT' w i) ∧ cochainMapOfHom D (ψT' w i) ≫ ρ = ρ ≫ cochainMapOfHom D (ψT w i)) ∧
      ∀ w, cochainMapOfHom D (ψU w) ≫ ι = ι ≫ cochainMapOfHom D (ψU' w) ∧ cochainMapOfHom D (ψU' w) ≫ ρ = ρ ≫ cochainMapOfHom D (ψU w) := by
  let _ : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} :=
    (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  let l := (Finset.univ : Finset {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}).toList
  have hl : ∀ a, a ∈ l := fun a => Finset.mem_toList.2 (Finset.mem_univ a)
  obtain ⟨hcU, hcT⟩ := heckeOps_twistedLattice_comm (Nat.le_succ_of_le h1) πU hψ'
  have hr := restr_twistedLatticeRep (R := R) (φR := φR) hc H hval
  let S : WeightUProductDescentData (twistedLatticeRep W εA R φR c') (twistedLatticeRep W εA R φR (c' + 1)) :=
    { hr := hr, hcc := h1, πU := πU, hπU := hπ, A := fun w => weightDiagonalAction W R w.1 (πU w),
      hA := fun w t ht => comm_twistedLatticeRep hneb hc w.1 (πU w) (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ w)) t ht,
      ψU' := ψU', hψ := hψ'.2, Fd := l.foldr (fun w g => ψU' w ≫ g) (𝟙 _),
      hlast := fun a => ArtinGaloisProofs.LevelInclusion.fold_last ψU' hcU l a (hl a), l := l, hl := hl }
  have hUc : ∀ w, ψU w ≫ incl hr = incl hr ≫ ψU' w := fun w => U_comm hr h1 w.2 (hψ.2 w) (hψ'.2 w)
  have hTc : ∀ w i, ψT w i ≫ incl hr = incl hr ≫ ψT' w i :=
    fun w i => T_comm hr h1 w.2 (i.val + 1) (hψ.1 w i) (hψ'.1 w i)
  have hab : incl hr ≫ weightUProductDescentHom S = l.foldr (fun w g => ψU w ≫ g) (𝟙 _) := by
    apply incl_cancel hr
    rw [Category.assoc, rho_incl]
    exact (ArtinGaloisProofs.LevelInclusion.fold_incl ψU ψU' _ hUc l).symm
  let F := groupCohomology.cochainsFunctor R (GL (Fin D.N) D.K)
  refine ⟨F.map (incl hr), F.map (weightUProductDescentHom S), l, l, ?_, ?_, fun w i => ?_, fun w => ?_⟩
  · exact (F.map_comp _ _).symm.trans ((congrArg F.map hab).trans (map_fold ψU l))
  · exact (F.map_comp _ _).symm.trans ((congrArg F.map (rho_incl S)).trans (map_fold ψU' l))
  · exact ⟨(F.map_comp _ _).symm.trans ((congrArg F.map (hTc w i)).trans (F.map_comp _ _)),
      (F.map_comp _ _).symm.trans ((congrArg F.map (rho_comm S (hTc w i)
        (ArtinGaloisProofs.LevelInclusion.fold_comm ψU' _ l fun a _ => hcT w i a))).trans (F.map_comp _ _))⟩
  · exact ⟨(F.map_comp _ _).symm.trans ((congrArg F.map (hUc w)).trans (F.map_comp _ _)),
      (F.map_comp _ _).symm.trans ((congrArg F.map (rho_comm S (hUc w)
        (ArtinGaloisProofs.LevelInclusion.fold_comm ψU' _ l fun a _ => hcU w a))).trans (F.map_comp _ _))⟩

end ArtinGaloisProofs.LevelInclusionWeight
