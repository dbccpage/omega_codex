import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.UniformLevel
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.CochainsModuloIdeal
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainReductionModIdeal
open ArtinGalois.Fam.UniformLevelHeckeOperators
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (W0 : BasicWeightData D)
  {R : Type} [CommRing R] [Algebra c.O R] {R' : Type} [CommRing R'] [Algebra c.O R']

theorem latticeReduction_smul (σ : R →ₐ[c.O] R') (a : R) (x : BasicLatticeBaseChange W0 (c := c) R) : jR W0 σ (a • x) = σ a • jR W0 σ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r v =>
    show jR W0 σ ((a * r) ⊗ₜ v) = σ a • ((σ r) ⊗ₜ v)
    show σ (a * r) ⊗ₜ v = _
    rw [map_mul, TensorProduct.smul_tmul']; rfl
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

theorem jR_surjective (σ : R →ₐ[c.O] R') (hs : Function.Surjective σ) : Function.Surjective (jR W0 (c := c) σ) :=
  TensorProduct.map_surjective hs Function.surjective_id

theorem latticeReduction_ker (σ : R →ₐ[c.O] R') (hs : Function.Surjective σ) (x : BasicLatticeBaseChange W0 (c := c) R) (hx : jR W0 σ x = 0) :
    x ∈ RingHom.ker σ.toRingHom • (⊤ : Submodule R (BasicLatticeBaseChange W0 (c := c) R)) := by
  have hex : Function.Exact (LinearMap.ker σ.toLinearMap).subtype σ.toLinearMap := LinearMap.exact_subtype_ker_map _
  obtain ⟨y, rfl⟩ := (rTensor_exact (DescendedBasicLattice c W0) hex hs x).1 hx
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul k v =>
    have e : ((k : R) ⊗ₜ v : BasicLatticeBaseChange W0 (c := c) R) = (k : R) • ((1 : R) ⊗ₜ v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, e]
    exact Submodule.smul_mem_smul (RingHom.mem_ker.2 (LinearMap.mem_ker.1 k.2)) trivial
  | add a b ha hb =>
    rw [map_add]
    refine add_mem (ha ?_) (hb ?_) <;>
      exact (rTensor_exact (DescendedBasicLattice c W0) hex hs _).2 ⟨_, rfl⟩

theorem twAct_change (σ : R →ₐ[c.O] R') {U : Type} (act : U → PadicGeneralLinearProduct D) (ε : U → Rˣ) (ε' : U → R'ˣ)
    (he : ∀ u, (ε' u : R') = σ (ε u)) (u : U) (hu : ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) (act u) x ∈ DescendedBasicLattice c W0)
    (x : BasicLatticeBaseChange W0 (c := c) R) :
    jR W0 σ (twAct (DescendedBasicLattice c W0) R act ε u x) = twAct (DescendedBasicLattice c W0) R' act ε' u (jR W0 σ x) := by
  simp only [twAct, dif_pos hu, LinearMap.smul_apply]
  rw [latticeReduction_smul, he]
  refine congrArg _ ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r v => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem tw_change (σ : R →ₐ[c.O] R') (hs : Function.Surjective σ) {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D)
    (ε : U → Rˣ) (ε' : U → R'ˣ) (he : ∀ u, (ε' u : R') = σ (ε u)) (h : TwIsAct (DescendedBasicLattice c W0) R act ε)
    (u : U) (x : BasicLatticeBaseChange W0 (c := c) R) :
    jR W0 σ (twRep (DescendedBasicLattice c W0) R act ε u x) = twRep (DescendedBasicLattice c W0) R' act ε' u (jR W0 σ x) := by
  have h1 : twAct (DescendedBasicLattice c W0) R' act ε' 1 = 1 := LinearMap.ext fun y => by
    obtain ⟨y, rfl⟩ := jR_surjective W0 σ hs y
    rw [← twAct_change W0 σ act ε ε' he 1 (h.1 1), h.2.1]; rfl
  have h2 : ∀ u v, twAct (DescendedBasicLattice c W0) R' act ε' (u * v) =
      twAct (DescendedBasicLattice c W0) R' act ε' u * twAct (DescendedBasicLattice c W0) R' act ε' v := fun u v => LinearMap.ext fun y => by
    obtain ⟨y, rfl⟩ := jR_surjective W0 σ hs y
    rw [Module.End.mul_apply, ← twAct_change W0 σ act ε ε' he _ (h.1 _), ← twAct_change W0 σ act ε ε' he _ (h.1 v),
      ← twAct_change W0 σ act ε ε' he _ (h.1 u), h.2.2]
    rfl
  simp only [twRep, dif_pos h.2, dif_pos (And.intro h1 h2)]
  exact twAct_change W0 σ act ε ε' he u (h.1 u) x

variable {φ : LevelWeightDiamondAlgebra D c n →+* R} {φ' : LevelWeightDiamondAlgebra D c n →+* R'} {cc : ℕ}

def repChange (σ : R →ₐ[c.O] R') (hs : Function.Surjective σ) (hφ : ∀ s, φ' s = σ (φ s))
    (hfg : (RingHom.ker σ.toRingHom).FG)
    (h : TwIsAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusInRing φ u.1)) :
    RepChange σ.toRingHom (baseChangeTwistedRep W0 φ cc) (baseChangeTwistedRep W0 φ' cc) where
  j := (jR W0 σ).toAddMonoidHom
  σsurj := hs
  surj := jR_surjective W0 σ hs
  smul := latticeReduction_smul W0 σ
  comm := tw_change W0 σ hs _ _ _ (fun _ => hφ _) h
  ker_coeffChange := latticeReduction_ker W0 σ hs
  fg := hfg

theorem map_ringZpow_of_isUnit (g : R →+* R') (x : R) (hx : IsUnit x) (e : ℤ) : g (ringZPow x e) = ringZPow (g x) e := by
  simp only [ringZPow]
  obtain ⟨u, rfl⟩ := hx
  have e1 : g (Ring.inverse (u : R)) = Ring.inverse (g u) := by
    rw [Ring.inverse_unit, show g (u : R) = ((Units.map g.toMonoidHom u : R'ˣ) : R') from rfl, Ring.inverse_unit]
    exact (Units.coe_map_inv (g : R →* R') u).symm
  split_ifs
  · exact map_pow g _ _
  · rw [map_pow, e1]

end ArtinGaloisProofs.CochainReductionModIdeal
