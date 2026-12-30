import Gln.ArtinConjecture.GaloisFields.Families.SignComparison.OperatorsAtLevel
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.SimpleUnobstructed
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.GaloisOperators
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.BracketOperators
import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.RankEquality
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisOperatorSign
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open ArtinGaloisProofs.cmpin (map_g_eq mem_eigencyclesAtPoint_iff_reindex By_iff matrixAtPoint_eq_submatrix reindexEquiv_submatrix_mulVec mem_generalisedCycles_iff_eigenspace baseChangedBoundaries_le_Gp evE GeneralisedEigenCycles)
open DworkFamily.St (Ql AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) {n cc : ℕ}
  (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K}
  (o : LevelOperatorChoice W0 f cc πU) {U' : Subgroup (FiniteAdelicGL₁₁ D)} {M : Type} [AddCommGroup M] [Module ℂ M]
  {σ : Representation ℂ (GL (Fin D.N) D.K) M} (i : ℕ)
  {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
variable (g : (Fin (C.rk n i) → Ql B.p) →ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i) {e : TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i}

def semilinearMapAtPoint (he : DegreeComparisonClauses o (U' := U') (σ := σ) i e) :
    (Fin (rankAtPoint (f.comp (prT D c n)) fun m => C.rk m i) → Ql B.p) →ₛₗ[(B.iC : Ql B.p →+* ℂ)] HcV D U' σ i where
  toFun x := e (g (evE f (fun m => C.rk m i) x))
  map_add' x y := (congrArg e ((congrArg g ((evE f (fun m => C.rk m i)).map_add x y)).trans (g.map_add _ _))).trans (e.map_add _ _)
  map_smul' a x := (congrArg e ((congrArg g ((evE f (fun m => C.rk m i)).map_smul a x)).trans (g.map_smul _ _))).trans (he.smul _ _)

variable (he : DegreeComparisonClauses o (U' := U') (σ := σ) i e)

theorem semilinearMapAtPoint_apply (x) : semilinearMapAtPoint C f o i g he x = e (g (evE f (fun m => C.rk m i) x)) := rfl

variable (hker : ∀ x ∈ baseChangeCycles C n (chS f) i, g x = 0 ↔ x ∈ baseChangedBoundaries C n (chS f) i)
  (hrange : (baseChangeCycles C n (chS f) i).map g = P3 o i)
  (hint : ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), ∀ x ∈ baseChangeCycles C n (chS f) i,
    g (((C.opT n (T D c n w (j.val + 1)) i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (g x))

theorem generalised_eigenpart_mem_cycles {v} (hv : v ∈ ArtinGaloisProofs.cmpin.GeneralisedEigenCycles C f i) : v ∈ baseChangeCycles C n (chS f) i := by
  obtain ⟨h, -⟩ := (mem_generalisedCycles_iff_eigenspace C f i).1 hv; exact h

theorem ge_cyc {x} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i) : evE f (fun m => C.rk m i) x ∈ baseChangeCycles C n (chS f) i :=
  generalised_eigenpart_mem_cycles C f i ((mem_eigencyclesAtPoint_iff_reindex C f i x).1 hx)

include hker hrange hint in
theorem ge_fix {x} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i) : g (evE f (fun m => C.rk m i) x) ∈ UnitPartEigenspace o i := by
  rw [← map_g_eq C o i g hker hrange hint]
  exact ⟨_, (mem_eigencyclesAtPoint_iff_reindex C f i x).1 hx, rfl⟩

include hker hrange hint in
theorem semilinearMapAtPoint_GE (hA : ∀ (w : PlaceOutsideLevel D n), w.1 ∉ badPlacesAtLevel D n → ∀ k, 0 < k → k ≤ D.N → ev D w.1 k (A w.1) = B.iC (f (T D c n w k)))
    {x} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i) : semilinearMapAtPoint C f o i g he x ∈ GeneralisedHeckeEigenspace₂ D U' σ (badPlacesAtLevel D n) A i :=
  ArtinGaloisProofs.GenEigenspaceTensorSums.map_GE o e he.smul he.eT (fun _ h => h) hA (ge_fix C f o i g hker hrange hint hx)

include hker in
theorem semilinearMapAtPoint_ker {x} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i) (h : semilinearMapAtPoint C f o i g he x = 0) :
    x ∈ C.Bc (f.comp (prT D c n)) i := by
  rw [semilinearMapAtPoint_apply] at h
  exact (By_iff C f i x).2 ((hker _ (ge_cyc C f i hx)).1 (he.inj (h.trans e.map_zero.symm)))

include hker in
theorem semilinearMapAtPoint_bd {x} (hx : x ∈ C.Bc (f.comp (prT D c n)) i) : semilinearMapAtPoint C f o i g he x = 0 := by
  have hb := (By_iff C f i x).1 hx
  rw [semilinearMapAtPoint_apply, (hker _ (generalised_eigenpart_mem_cycles C f i (baseChangedBoundaries_le_Gp C f i hb))).2 hb, map_zero]

include hker hrange hint in
theorem semilinearMapAtPoint_onto {z} (hz : z ∈ UnitPartEigenspace o i) : ∃ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i, semilinearMapAtPoint C f o i g he x = e z := by
  rw [← map_g_eq C o i g hker hrange hint] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  refine ⟨(evE f fun m => C.rk m i).symm v, (mem_eigencyclesAtPoint_iff_reindex C f i _).2 ?_, ?_⟩
  · rw [LinearEquiv.apply_symm_apply]; exact hv
  · exact congrArg (fun u => e (g u)) (LinearEquiv.apply_symm_apply _ v)

theorem semilinearMapAtPoint_hY_mulVec {h : RamifiedHeckeFunction D c W0} {ψ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)}
    (hψ : IsTwistedHeckeOperator W0 f cc h ψ)
    (hH : ∀ (hh : RamifiedHeckeFunction D c W0) (ψ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)),
      IsTwistedHeckeOperator W0 f cc hh ψ → ∀ x ∈ baseChangeCycles C n (chS f) i,
        g (((C.opH n hh i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D ψ) (g x))
    {x} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i) :
    C.hY (f.comp (prT D c n)) h i *ᵥ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i ∧
      semilinearMapAtPoint C f o i g he (C.hY (f.comp (prT D c n)) h i *ᵥ x) = e (cohomologyEndomorphism i (cochainMapOfHom D ψ) (g (evE f (fun m => C.rk m i) x))) := by
  refine ⟨(ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f _).1 (ArtinGaloisProofs.f7_71.hY_mulVec_mem_GEs C n f h ((ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f x).2 hx)), ?_⟩
  show e (g (evE f (fun m => C.rk m i) (matrixFamilyAtPoint _ (fun m => C.opH m h i) *ᵥ x))) = _
  erw [matrixAtPoint_eq_submatrix,
    reindexEquiv_submatrix_mulVec f (rk := fun m => C.rk m i) (rk' := fun m => C.rk m i)]
  exact congrArg e (hH h ψ hψ _ (ge_cyc C f i hx))

theorem semilinearMapAtPoint_gY_mulVec {γ : AbsGaloisRat} {hγ' : GalK D γ⁻¹}
    {φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)}
    (hG : ∀ x ∈ baseChangeCycles C n (chS f) i,
      g (((C.opG n γ i).map (chS f)) *ᵥ x) = (groupCohomology.map (gK D γ⁻¹ hγ') φ i).hom (g x))
    {x} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i) :
    semilinearMapAtPoint C f o i g he (C.galoisMatrixAtPoint (f.comp (prT D c n)) γ i *ᵥ x) =
      e ((groupCohomology.map (gK D γ⁻¹ hγ') φ i).hom (g (evE f (fun m => C.rk m i) x))) := by
  show e (g (evE f (fun m => C.rk m i) (matrixFamilyAtPoint _ (fun m => C.opG m γ i) *ᵥ x))) = _
  erw [matrixAtPoint_eq_submatrix,
    reindexEquiv_submatrix_mulVec f (rk := fun m => C.rk m i) (rk' := fun m => C.rk m i)]
  exact congrArg e (hG _ (ge_cyc C f i hx))

end ArtinGaloisProofs.GaloisOperatorSign
