import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.OperatorComparison
import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.RankEquality
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ComparisonOperatorOnCycles
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section key
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) {n : ℕ}
  {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ} {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K}

theorem opL_mulVec_mem_baseChangedCycles (w : RamanujanSelberg.Pl D.K) (pl : Bool) (j i : ℕ) {x : Fin (C.rk n i) → Ql B.p}
    (hx : x ∈ baseChangeCycles C n (chS f) i) : (C.opL n w pl j i).map (chS f) *ᵥ x ∈ baseChangeCycles C n (chS f) i := by
  simp only [baseChangeCycles, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, C.opLc n w pl j i, Matrix.map_mul, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_zero]

theorem scalar_mod (o : LevelOperatorChoice W0 f cc πU) (g : (Fin (C.rk n D.β) → Ql B.p) →ₗ[Ql B.p] TwistedPadicCohomology W0 f cc D.β)
    (hker : ∀ x ∈ baseChangeCycles C n (chS f) D.β, g x = 0 ↔ x ∈ baseChangedBoundaries C n (chS f) D.β)
    (hmap : (ArtinGaloisProofs.cmpin.GeneralisedEigenCycles C f D.β).map g = UnitPartEigenspace o D.β)
    (M : ∀ m, Matrix (Fin (C.rk m D.β)) (Fin (C.rk m D.β)) (LevelWeightDiamondAlgebra D c m))
    (hcyc : ∀ x ∈ baseChangeCycles C n (chS f) D.β, (M n).map (chS f) *ᵥ x ∈ baseChangeCycles C n (chS f) D.β)
    (E : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β))
    (hE : ∀ x ∈ baseChangeCycles C n (chS f) D.β, g ((M n).map (chS f) *ᵥ x) = E (g x))
    (s : Ql B.p) (hs : ∀ u ∈ UnitPartEigenspace o D.β, E u = s • u)
    (x : Fin (rankAtPoint (f.comp (evN n)) fun m => C.rk m D.β) → Ql B.p)
    (hx : x ∈ GEy (f.comp (evN n)) C.rk C.d C.opT D.β) :
    matrixFamilyAtPoint (f.comp (evN n)) M *ᵥ x - s • x ∈ BoundariesAtPoint₂ (f.comp (evN n)) C.rk C.d D.β := by
  have hx' := (ArtinGaloisProofs.cmpin.mem_eigencyclesAtPoint_iff_reindex C f D.β x).1 hx
  obtain ⟨hvc, -⟩ := (ArtinGaloisProofs.cmpin.mem_generalisedCycles_iff_eigenspace C f D.β).1 hx'
  rw [ArtinGaloisProofs.cmpin.By_iff, map_sub, map_smul, ArtinGaloisProofs.cmpin.matrixAtPoint_eq_submatrix,
    ArtinGaloisProofs.cmpin.reindexEquiv_submatrix_mulVec f (rk := fun m => C.rk m D.β) (rk' := fun m => C.rk m D.β)]
  have hfix : g (ArtinGaloisProofs.cmpin.evE f (fun m => C.rk m D.β) x) ∈ UnitPartEigenspace o D.β := hmap ▸ ⟨_, hx', rfl⟩
  refine (hker _ (Submodule.sub_mem _ (hcyc _ hvc) (Submodule.smul_mem _ _ hvc))).1 ?_
  rw [map_sub, map_smul, hE _ hvc, hs _ hfix, sub_self]
end key
end ArtinGaloisProofs.ComparisonOperatorOnCycles
