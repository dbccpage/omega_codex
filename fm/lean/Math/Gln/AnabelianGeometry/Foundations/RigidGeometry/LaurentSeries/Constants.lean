import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.NormedRing
noncomputable section
open Filter Topology BoundedContinuousFunction PadicSections.G.LtL_L0_A PadicSections.G.LtL_L0_B
namespace PadicSections.G.LtL_L0_C

variable {S : Type} [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]

def BoundedLaurentConst (s : S) : R1 S :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i : ℤ => if i = 0 then s else 0) ‖s‖
    (fun i => by split_ifs <;> simp),
   tendsto_const_nhds.congr' (eventually_atBot.2 ⟨-1, fun i hi => by simp [show i ≠ 0 by omega]⟩)⟩

omit [IsUltrametricDist S] [CompleteSpace S] in
theorem boundedLaurentConst_coeff (s : S) (i : ℤ) : (BoundedLaurentConst s).1 i = if i = 0 then s else 0 := rfl

omit [CompleteSpace S] in
theorem boundedLaurentConst_mul (s t : S) : BoundedLaurentConst (s * t) = BoundedLaurentConst s * BoundedLaurentConst t := boundedLaurent_ext fun n => by
  rw [boundedLaurent_mul_coeff]
  show (if n = 0 then s * t else 0) = ∑' i, (BoundedLaurentConst s).1 i * (BoundedLaurentConst t).1 (n - i)
  rw [tsum_eq_single 0 (fun b hb => by simp [boundedLaurentConst_coeff, hb])]
  by_cases hn : n = 0 <;> simp [boundedLaurentConst_coeff, hn]

def BoundedLaurentConstRingHom (r : ℕ) : S →+* (Fin (r + 1) → R1 S) where
  toFun s := fun _ => BoundedLaurentConst s
  map_one' := funext fun _ => boundedLaurent_ext fun n => rfl
  map_mul' s t := funext fun _ => boundedLaurentConst_mul s t
  map_zero' := funext fun _ => boundedLaurent_ext fun n => by
    show (if n = 0 then (0 : S) else 0) = 0
    simp
  map_add' s t := funext fun _ => boundedLaurent_ext fun n => by
    show (if n = 0 then s + t else 0) = (if n = 0 then s else 0) + (if n = 0 then t else 0)
    by_cases hn : n = 0 <;> simp [hn]

def BoundedLaurentCoeffHom (r : ℕ) : (Fin (r + 1) → R1 S) →+ PadicSections.G.LocalCurveModels.LaurentCoefficientFamily r S where
  toFun x := fun j i => (x j).1 i
  map_zero' := rfl
  map_add' _ _ := rfl

def BoundedLaurentProductRing (r : ℕ) (hS : PadicSections.G.LocalCurveModels.IsCompleteUltrametricRing S) : PadicSections.G.LocalCurveModels.Lr r S (Fin (r + 1) → R1 S) where
  co := BoundedLaurentCoeffHom r
  c := BoundedLaurentConstRingHom r
  ul := hS
  nr x ρ hρ := by
    rw [pi_norm_le_iff_of_nonneg hρ]
    exact forall_congr' fun j => (BoundedContinuousFunction.norm_le hρ : ‖(x j).1‖ ≤ ρ ↔ _)
  rg f := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨‖x‖, fun j i => (norm_apply_le_norm_R1 (x j) i).trans (norm_le_pi_norm x j)⟩, fun j => boundedLaurent_tendsto_atBot (x j)⟩
    · rintro ⟨⟨M, hM⟩, ht⟩
      exact ⟨fun j => ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (f j) M (hM j), ht j⟩, rfl⟩
  mu x y j n := (summable_convolution_of_bounded_of_tendsto_zero (norm_apply_le_norm_R1 (x j)) (norm_apply_le_norm_R1 (y j)) (boundedLaurent_tendsto_atBot (x j)) (boundedLaurent_tendsto_atBot (y j)) n).hasSum
  cs _ _ _ := rfl

end PadicSections.G.LtL_L0_C

namespace PadicSections.G.LocalCurveModels

theorem L0_holds : L0 := by
  intro r S _ hS
  have := hS.1
  have := hS.2.1
  exact ⟨Fin (r + 1) → PadicSections.G.LtL_L0_B.R1 S, inferInstance, ⟨PadicSections.G.LtL_L0_C.BoundedLaurentProductRing r hS⟩⟩

end PadicSections.G.LocalCurveModels
