import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning

universe u v w

open AlgebraicGeometry CategoryTheory

namespace Hironaka

private theorem listProd_map_pow_add {M : Type u} [CommMonoid M] (f : ℕ → M) (c d : ℕ → ℕ) :
    ∀ L : List ℕ, ((L.map fun j => f j ^ c j).prod * (L.map fun j => f j ^ d j).prod)
      = (L.map fun j => f j ^ (c j + d j)).prod := by
  intro L
  rw [← List.prod_map_mul]
  simp [pow_add]

private theorem idealOf_iSup {X : Scheme.{u}} {ι : Type v} (f : ι → X.IdealSheafData)
    (U : X.affineOpens) : (⨆ i, f i).ideal U = ⨆ i, (f i).ideal U := by simp

private theorem mul_le_of_iSup {X : Scheme.{u}} {ι : Type v} {κ : Type w}
    (f : ι → X.IdealSheafData) (g : κ → X.IdealSheafData) (h : X.IdealSheafData)
    (H : ∀ i j, f i * g j ≤ h) : (⨆ i, f i) * (⨆ j, g j) ≤ h := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  show (⨆ i, f i).ideal U * (⨆ j, g j).ideal U ≤ h.ideal U
  rw [idealOf_iSup, idealOf_iSup, Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  exact Scheme.IdealSheafData.le_def.mp (H i j) U

private theorem mul_le_mul_idealSheaf {X : Scheme.{u}} {a b c d : X.IdealSheafData}
    (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  show a.ideal U * c.ideal U ≤ b.ideal U * d.ideal U
  exact Ideal.mul_mono (Scheme.IdealSheafData.le_def.mp h1 U)
    (Scheme.IdealSheafData.le_def.mp h2 U)

theorem tunedSheaf_succ_le : TunedSheafSuccLeStatement.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s
  rw [tunedSheaf_eq, tunedSheaf_eq]
  refine iSup_le fun c => ?_
  exact le_iSup_of_le ⟨c.1, le_trans (Nat.le_succ s) c.2⟩ le_rfl

theorem tunedSheaf_mul_le : TunedSheafMulLeStatement.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s t
  rw [tunedSheaf_eq, tunedSheaf_eq, tunedSheaf_eq]
  refine mul_le_of_iSup _ _ _ fun c d => ?_
  refine le_iSup_of_le ⟨fun j => c.1 j + d.1 j, ?_⟩ (le_of_eq ?_)
  · show s + t ≤ ∑ j ∈ Finset.range m, (m - j) * (c.1 j + d.1 j)
    have hsum : ∑ j ∈ Finset.range m, (m - j) * (c.1 j + d.1 j)
        = (∑ j ∈ Finset.range m, (m - j) * c.1 j) + ∑ j ∈ Finset.range m, (m - j) * d.1 j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.mul_add _ _ _
    have h1 := c.2
    have h2 := d.2
    omega
  · exact listProd_map_pow_add (fun j => derivIdealSheafIter k p j I) c.1 d.1 (List.range m)

theorem tunedSheaf_pow_le (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hI : MaxOrderEq I m) (s j : ℕ) (hj : 1 ≤ j) :
    tunedSheaf k p I m s ^ j ≤ tunedSheaf k p I m (j * s) := by
  induction j, hj using Nat.le_induction with
  | base => exact le_of_eq (by rw [pow_one, one_mul])
  | succ n _ ih =>
      calc tunedSheaf k p I m s ^ (n + 1)
          = tunedSheaf k p I m s ^ n * tunedSheaf k p I m s := pow_succ _ _
        _ ≤ tunedSheaf k p I m (n * s) * tunedSheaf k p I m s :=
            mul_le_mul_idealSheaf ih le_rfl
        _ ≤ tunedSheaf k p I m (n * s + s) := tunedSheaf_mul_le k X p I m hm hI (n * s) s
        _ = tunedSheaf k p I m ((n + 1) * s) := by rw [Nat.succ_mul]

theorem tunedSheaf_pow_lcmUpTo_le (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hI : MaxOrderEq I m) (r j : ℕ) (hj : 1 ≤ j) :
    tunedSheaf k p I m (r * lcmUpTo m) ^ j ≤ tunedSheaf k p I m (j * (r * lcmUpTo m)) :=
  tunedSheaf_pow_le k X p I m hm hI (r * lcmUpTo m) j hj

end Hironaka
