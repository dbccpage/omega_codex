import Gln.AnabelianGeometry.Foundations.LieTheory.LieLatticeGluing.PowerCongruentOne
import Gln.AnabelianGeometry.Foundations.LieTheory.LieLatticeGluing.InvolutionTrivial
import Gln.AnabelianGeometry.Foundations.LieTheory.LieLatticeGluing.FractionAlgebra

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Filter

section
variable {p : ℕ} [Fact p.Prime] {R R0 HH : Type} [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [TopologicalSpace R] [WRing p R] [CommRing R0] [IsDomain R0] [Algebra ℤ_[p] R0]
    [TopologicalSpace R0] [WRing p R0] [Group HH] [TopologicalSpace HH] [IsTopologicalGroup HH]
    {n : ℕ} {rh : HH →* Matrix.GeneralLinearGroup (Fin n) R}
    {pi : HH →* Matrix.GeneralLinearGroup (Fin 2) R0}

omit [TopologicalSpace R] [WRing p R] [IsDomain R0] [TopologicalSpace R0] [WRing p R0] in
theorem mapMatrix_fractionRing_smul (a : ℤ_[p]) (Y : Matrix (Fin n) (Fin n) R) :
    (algebraMap R (FractionRing R)).mapMatrix (a • Y) =
      algebraMap ℤ_[p] (FractionRing R) a • (algebraMap R (FractionRing R)).mapMatrix Y := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply, smul_eq_mul]

omit [TopologicalSpace R] [WRing p R] [IsDomain R0] [TopologicalSpace R0] [WRing p R0] in
theorem exists_fracMat_sub_one_approximation {x : MatrixProdAlgebra n R R0} (hx : x ∈ LL p (CommutatorClosureImage rh pi)) :
    ∃ (h : ℕ → HH) (c : ℕ → ℕ), (∀ m, h m ∈ ClosedCommutator HH) ∧ Tendsto c atTop atTop ∧
      ∀ m, ∃ y : Matrix (Fin n) (Fin n) R,
        algebraMap ℤ_[p] (FractionRing R) ((p : ℤ_[p]) ^ m) •
          (algebraMap R (FractionRing R)).mapMatrix x.1 =
        fracMat (rh (h m)) - 1 - algebraMap ℤ_[p] (FractionRing R) ((p : ℤ_[p]) ^ (m + c m)) •
          (algebraMap R (FractionRing R)).mapMatrix y := by
  obtain ⟨g, c, hg, hc, hd⟩ := hx
  have hh : ∀ m, ∃ h ∈ ClosedCommutator HH, RepresentationPairHom rh pi h = g m := fun m => Subgroup.mem_map.1 (hg m)
  choose h hh he using hh
  refine ⟨h, c, hh, hc, fun m => ?_⟩
  obtain ⟨y, hy⟩ := isDivisibleByPrimePow_fst (hd m)
  refine ⟨y, ?_⟩
  have e1 : ((g m : (MatrixProdAlgebra n R R0)ˣ) : MatrixProdAlgebra n R R0).1 = (rh (h m) : Matrix (Fin n) (Fin n) R) := by
    rw [← he m, representationPairHom_coe]
  simp only [Prod.fst_sub, Prod.fst_one, Prod.smul_fst, e1] at hy
  have h2 := congrArg (algebraMap R (FractionRing R)).mapMatrix hy
  rw [map_sub, map_sub, map_one, mapMatrix_fractionRing_smul, mapMatrix_fractionRing_smul] at h2
  have h3 : fracMat (rh (h m)) = (algebraMap R (FractionRing R)).mapMatrix
      (rh (h m) : Matrix (Fin n) (Fin n) R) := rfl
  rw [h3]
  rw [← h2]
  abel

theorem mulVec_mem_of_stableBy {x : MatrixProdAlgebra n R R0} (hx : x ∈ LL p (CommutatorClosureImage rh pi))
    (Z' : Submodule (FractionRing R) (Fin n → FractionRing R)) (hZ : StableBy rh (ClosedCommutator HH) Z') :
    ∀ z ∈ Z', ((algebraMap R (FractionRing R)).mapMatrix x.1).mulVec z ∈ Z' := by
  haveI : Module.Free ℤ_[p] R := WRing.free
  haveI : Module.Finite ℤ_[p] R := WRing.fin
  intro z hz
  obtain ⟨h, c, hh, hc, hrel⟩ := exists_fracMat_sub_one_approximation hx
  let φ : Matrix (Fin n) (Fin n) R →ₗ[ℤ_[p]] (Fin n → FractionRing R) ⧸ Z' :=
    { toFun := fun Y => Submodule.Quotient.mk (((algebraMap R (FractionRing R)).mapMatrix Y).mulVec z)
      map_add' := fun Y Y' => by
        simp only [map_add, Matrix.add_mulVec, Submodule.Quotient.mk_add]
      map_smul' := fun a Y => by
        simp only [RingHom.id_apply]
        rw [mapMatrix_fractionRing_smul, Matrix.smul_mulVec, Submodule.Quotient.mk_smul, algebraMap_smul] }
  have hp0 : ∀ k, algebraMap ℤ_[p] (FractionRing R) ((p : ℤ_[p]) ^ k) ≠ 0 := fun k =>
    (map_ne_zero_iff _ (padicInt_algebraMap_fractionRing_injective p R)).2
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  have key : (Submodule.Quotient.mk (((algebraMap R (FractionRing R)).mapMatrix x.1).mulVec z) :
      (Fin n → FractionRing R) ⧸ Z') = 0 := by
    apply eq_zero_of_forall_pow_smul_map_tendsto p φ _ c hc
    intro m
    obtain ⟨y, hy⟩ := hrel m
    refine ⟨-y, ?_⟩
    apply smul_right_injective _ (hp0 m)
    have hA : (Submodule.Quotient.mk ((fracMat (rh (h m))).mulVec z) : (Fin n → FractionRing R) ⧸ Z') = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (hZ _ (hh m) z hz)
    have hzq : (Submodule.Quotient.mk z : (Fin n → FractionRing R) ⧸ Z') = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hz
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Submodule.Quotient.mk_smul, ← Matrix.smul_mulVec, hy, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, hA, hzq,
      ← algebraMap_smul (FractionRing R) ((p : ℤ_[p]) ^ (c m)), smul_smul, ← map_mul, ← pow_add,
      map_neg, Matrix.neg_mulVec, Submodule.Quotient.mk_neg, Matrix.smul_mulVec,
      Submodule.Quotient.mk_smul, smul_neg]
    abel
  exact (Submodule.Quotient.mk_eq_zero _).1 key

theorem commute_mapMatrix_of_commute {x : MatrixProdAlgebra n R R0} (hx : x ∈ LL p (CommutatorClosureImage rh pi))
    (cc : Matrix (Fin n) (Fin n) (FractionRing R))
    (hcc : ∀ g ∈ ClosedCommutator HH, cc * fracMat (rh g) = fracMat (rh g) * cc) :
    cc * (algebraMap R (FractionRing R)).mapMatrix x.1 =
      (algebraMap R (FractionRing R)).mapMatrix x.1 * cc := by
  haveI : Module.Free ℤ_[p] R := WRing.free
  haveI : Module.Finite ℤ_[p] R := WRing.fin
  obtain ⟨h, c, hh, hc, hrel⟩ := exists_fracMat_sub_one_approximation hx
  let φ : Matrix (Fin n) (Fin n) R →ₗ[ℤ_[p]] Matrix (Fin n) (Fin n) (FractionRing R) :=
    { toFun := fun Y => cc * (algebraMap R (FractionRing R)).mapMatrix Y -
        (algebraMap R (FractionRing R)).mapMatrix Y * cc
      map_add' := fun Y Y' => by
        simp only [map_add, mul_add, add_mul]; abel
      map_smul' := fun a Y => by
        simp only [RingHom.id_apply]
        rw [mapMatrix_fractionRing_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, algebraMap_smul] }
  have hp0 : ∀ k, algebraMap ℤ_[p] (FractionRing R) ((p : ℤ_[p]) ^ k) ≠ 0 := fun k =>
    (map_ne_zero_iff _ (padicInt_algebraMap_fractionRing_injective p R)).2
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_pow_smul_map_tendsto p φ _ c hc
  intro m
  obtain ⟨y, hy⟩ := hrel m
  refine ⟨-y, ?_⟩
  apply smul_right_injective _ (hp0 m)
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [smul_sub, ← mul_smul_comm, ← smul_mul_assoc, hy, mul_sub, mul_sub, sub_mul, sub_mul,
    hcc _ (hh m), mul_one, one_mul, ← algebraMap_smul (FractionRing R) ((p : ℤ_[p]) ^ (c m)),
    smul_smul, ← map_mul, ← pow_add, map_neg, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  simp only [smul_sub, smul_neg]
  abel

end

end Hzk
end G
end PadicSections
