import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.Homotopy
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.cmpin
open ArtinGalois.Fam
section quot
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) {n : ℕ} {L : Type} [Field L]
  (f : AbstractLevelHeckeAlgebra D c n →+* L) (i : ℕ)

def Bd : Submodule L (baseChangedCycles C n (chS f) i) := (baseChangedBoundaries C n (chS f) i).comap (baseChangedCycles C n (chS f) i).subtype
abbrev FibreCohomology : Type := (baseChangedCycles C n (chS f) i) ⧸ Bd C f i
def HeckeOnCycles (t : AbstractLevelHeckeAlgebra D c n) : baseChangedCycles C n (chS f) i →ₗ[L] baseChangedCycles C n (chS f) i :=
  ((C.opT n t i).map (chS f)).mulVecLin.restrict (fun _ hx => cyc_inv C f t hx)
def HeckeOnFibreCohomology (t : AbstractLevelHeckeAlgebra D c n) : Module.End L (FibreCohomology C f i) :=
  (Bd C f i).mapQ (Bd C f i) (HeckeOnCycles C f i t) (fun _ hx => hecke_mulVec_mem_baseChangedBoundaries C f t hx)

theorem Th_mk (t : AbstractLevelHeckeAlgebra D c n) (x : baseChangedCycles C n (chS f) i) :
    HeckeOnFibreCohomology C f i t (Submodule.Quotient.mk x) = Submodule.Quotient.mk (HeckeOnCycles C f i t x) := rfl

theorem coe_ZM_eq_mulVec (t : AbstractLevelHeckeAlgebra D c n) (x : baseChangedCycles C n (chS f) i) :
    ((HeckeOnCycles C f i t x : baseChangedCycles C n (chS f) i) : Fin (C.rk n i) → L) = (C.opT n t i).map (chS f) *ᵥ (x : Fin (C.rk n i) → L) := rfl

theorem mk_eq_iff (x y : baseChangedCycles C n (chS f) i) :
    (Submodule.Quotient.mk x : FibreCohomology C f i) = Submodule.Quotient.mk y ↔
      ((x : Fin (C.rk n i) → L) - y) ∈ baseChangedBoundaries C n (chS f) i := by
  rw [Submodule.Quotient.eq]; rfl

theorem mk_eq_zero_iff (x : baseChangedCycles C n (chS f) i) :
    (Submodule.Quotient.mk x : FibreCohomology C f i) = 0 ↔ (x : Fin (C.rk n i) → L) ∈ baseChangedBoundaries C n (chS f) i := by
  rw [Submodule.Quotient.mk_eq_zero]; rfl

theorem Th_mul (s t : AbstractLevelHeckeAlgebra D c n) : HeckeOnFibreCohomology C f i (s * t) = HeckeOnFibreCohomology C f i s * HeckeOnFibreCohomology C f i t := by
  refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun x => ?_
  rw [Module.End.mul_apply, Th_mk, Th_mk, Th_mk, mk_eq_iff, coe_ZM_eq_mulVec, coe_ZM_eq_mulVec, coe_ZM_eq_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.map_mul]
  exact htpy_sub C f (C.opT_mul n s t) x.2

theorem Th_add (s t : AbstractLevelHeckeAlgebra D c n) : HeckeOnFibreCohomology C f i (s + t) = HeckeOnFibreCohomology C f i s + HeckeOnFibreCohomology C f i t := by
  refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun x => ?_
  rw [LinearMap.add_apply, Th_mk, Th_mk, Th_mk, ← Submodule.Quotient.mk_add, mk_eq_iff]
  simp only [Submodule.coe_add, coe_ZM_eq_mulVec]
  rw [← Matrix.add_mulVec, ← Matrix.map_add _ (map_add (chS f))]
  exact htpy_sub C f (C.opT_add n s t) x.2

theorem Th_one : HeckeOnFibreCohomology C f i 1 = 1 := by
  refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun x => ?_
  rw [Th_mk, Module.End.one_apply, mk_eq_iff, coe_ZM_eq_mulVec]
  have := htpy_sub C f (C.opT1 n) x.2
  simpa [Matrix.map_one _ (map_zero (chS f)) (map_one (chS f))] using this

theorem smul_one_map (s : LevelWeightDiamondAlgebra D c n) :
    (s • (1 : Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))).map (chS f) = chS f s • 1 := by
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem Th_alg (s : LevelWeightDiamondAlgebra D c n) : HeckeOnFibreCohomology C f i (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = f (algebraMap _ _ s) • 1 := by
  refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun x => ?_
  rw [Th_mk, LinearMap.smul_apply, Module.End.one_apply, ← Submodule.Quotient.mk_smul, mk_eq_iff, coe_ZM_eq_mulVec]
  have := htpy_sub C f (C.opT_algebraMap n s) x.2
  rw [smul_one_map, Matrix.smul_mulVec, Matrix.one_mulVec] at this
  exact this

def ThR : AbstractLevelHeckeAlgebra D c n →+* Module.End L (FibreCohomology C f i) where
  toFun := HeckeOnFibreCohomology C f i
  map_one' := Th_one C f i
  map_mul' := Th_mul C f i
  map_zero' := by
    have h := Th_add C f i 0 0
    rw [add_zero] at h
    have h2 : HeckeOnFibreCohomology C f i 0 + HeckeOnFibreCohomology C f i 0 = HeckeOnFibreCohomology C f i 0 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h2
  map_add' := Th_add C f i

theorem heckeAction_eq_heckeOnFibreCohomology (t : AbstractLevelHeckeAlgebra D c n) : ThR C f i t = HeckeOnFibreCohomology C f i t := rfl
end quot
end ArtinGaloisProofs.cmpin
