import Gln.ForMathlib.NumberTheory.Buildings.Defs
import Gln.ForMathlib.NumberTheory.Buildings.Uniformizer.Defs

open Module

namespace Science.Buildings

section Norms

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V] {ι : Type*}

namespace UltraNorm

def restrict (x : UltraNorm K V) (H : Submodule K V) : UltraNorm K H :=
  { x.toSeminorm.comp H.subtype with
    eq_zero_of_map_eq_zero' _ hv := Subtype.ext (x.eq_zero_of_map_eq_zero' _ hv)
    isNonarchimedean' v w := x.map_add_le_max v w }

def FormsBounded (x : UltraNorm K V) : Prop :=
  ∀ φ : V →ₗ[K] K, ∃ C > 0, ∀ v, ‖φ v‖ ≤ C * x v

variable [IsUltrametricDist K]

noncomputable def ofBasis [Finite ι] (b : Basis ι K V) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    UltraNorm K V :=
  have hle (v : V) (i : ι) : ‖b.repr v i‖ * w i ≤ ⨆ i, ‖b.repr v i‖ * w i :=
    le_ciSup (f := fun i => ‖b.repr v i‖ * w i) (Set.finite_range _).bddAbove i
  have h0 (v : V) : 0 ≤ ⨆ i, ‖b.repr v i‖ * w i :=
    Real.iSup_nonneg fun i => mul_nonneg (norm_nonneg _) (hw i).le
  have hna : IsNonarchimedean fun v => ⨆ i, ‖b.repr v i‖ * w i := fun v v' => by
    refine Real.iSup_le (fun i => ?_) (le_max_of_le_left (h0 v))
    refine le_trans ?_ (max_le_max (hle v i) (hle v' i))
    rw [← max_mul_of_nonneg _ _ (hw i).le, map_add]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (hw i).le
  { toFun v := ⨆ i, ‖b.repr v i‖ * w i
    map_zero' := by simp
    add_le' v v' := (hna v v').trans (max_le_add_of_nonneg (h0 v) (h0 v'))
    neg' v := by simp
    smul' c v := by
      simp only [_root_.map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
      exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm
    eq_zero_of_map_eq_zero' v hv := b.ext_elem fun i => by
      have := (hle v i).trans_eq hv
      have := hw i
      have : ‖b.repr v i‖ ≤ 0 := by nlinarith [norm_nonneg (b.repr v i)]
      simpa using this
    isNonarchimedean' := hna }

end UltraNorm

end Norms

section Lattices

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V]

variable (R K) in
@[reducible] noncomputable def normedField : NormedField K :=
  ((IsDiscreteValuationRing.maximalIdeal R).adicAbv (K := K) (b := 2) one_lt_two).toNormedField

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
instance instIsLatticeValSubmodule (L : Lattice R K V) : L.1.IsLattice K := L.2

noncomputable def Lattice.basis (L : Lattice R K V) :
    Basis (Free.ChooseBasisIndex R L.1) K V :=
  (Free.chooseBasis R L.1).extendOfIsLattice K

end Lattices

@[irreducible] noncomputable def Lattice.gauge {R K V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [NormedField K] [IsUltrametricDist K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    (L : Lattice R K V) : UltraNorm K V :=
  .ofBasis L.basis 1 fun _ => one_pos

end Science.Buildings
