import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LaurentUnitCriterion
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
section KT
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
  (T : Subring S) (hT : IsClosed (T : Set S))

theorem isCompleteUltrametricRing_subring_of_isClosed {X : Type} [NormedCommRing X] (hX : IsCompleteUltrametricRing X) (U : Subring X) (hU : IsClosed (U : Set X)) : IsCompleteUltrametricRing U := by
  have := hX.2.1
  exact ⟨⟨fun x y z => @IsUltrametricDist.dist_triangle_max X _ hX.1 x y z⟩, hU.completeSpace_coe, hX.2.2⟩

def CoeffSubringLaurentRing : Lr r T (CoeffSubringSeries C T hT) where
  co := { toFun := fun x j n => ⟨C.co x.1 j n, x.2 j n⟩
          map_zero' := by funext j n; apply Subtype.ext; simp
          map_add' := fun x y => by funext j n; apply Subtype.ext; simp }
  c := { toFun := fun s => ⟨C.c s, fun j n => by rw [C.cs]; split_ifs; exacts [s.2, T.zero_mem]⟩
         map_one' := Subtype.ext (map_one _)
         map_mul' := fun s t => Subtype.ext (map_mul _ _ _)
         map_zero' := Subtype.ext (map_zero _)
         map_add' := fun s t => Subtype.ext (map_add _ _ _) }
  ul := isCompleteUltrametricRing_subring_of_isClosed C.ul T hT
  nr x ρ hρ := C.nr x.1 ρ hρ
  rg f := by
    constructor
    · rintro ⟨x, rfl⟩
      have := (C.rg (C.co x.1)).1 ⟨x.1, rfl⟩
      exact ⟨this.1, fun j => tendsto_subtype_rng.2 (this.2 j)⟩
    · rintro ⟨hb, ht⟩
      obtain ⟨x, hx⟩ := (C.rg (fun j i => (f j i : S))).2 ⟨hb, fun j => tendsto_subtype_rng.1 (ht j)⟩
      refine ⟨⟨x, fun j n => by rw [hx]; exact (f j n).2⟩, ?_⟩
      funext j n; apply Subtype.ext
      change C.co x j n = (f j n : S)
      rw [hx]
  mu x y j n := by
    have h := C.mu x.1 y.1 j n
    rw [← (Topology.IsInducing.subtypeVal (t := (T : Set S))).hasSum_iff (g := T.subtype)]
    exact h
  cs s j i := by
    apply Subtype.ext
    change C.co (C.c s) j i = ((if i = 0 then s else 0 : T) : S)
    rw [C.cs]; split_ifs <;> rfl

theorem coe_co_coeffSubringLaurentRing (x : CoeffSubringSeries C T hT) (j : Fin (r + 1)) (n : ℤ) : ((CoeffSubringLaurentRing C T hT).co x j n : S) = C.co x.1 j n := rfl

theorem exists_inv_mem_coeffSubringSeries {z : K} (hz : z ∈ CoeffSubringSeries C T hT) (N : Fin (r + 1) → ℤ) (ρ' : ℝ) (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1)
    (h0 : ∀ j, ∃ v ∈ T, C.co z j (N j) * v = 1 ∧ ‖v‖ ≤ 1) (h1 : ∀ j i, ‖C.co z j i‖ ≤ 1)
    (h2 : ∀ j i, i < N j → ‖C.co z j i‖ ≤ ρ') : ∃ y ∈ CoeffSubringSeries C T hT, z * y = 1 ∧ ‖y‖ ≤ 1 := by
  have hK : IsCompleteUltrametricRing K := ⟨C.um.1, C.um.2.1, C.um.2.2.1⟩
  obtain ⟨y, hy, hn⟩ := exists_inv_of_unit_leading_coeff (CoeffSubringLaurentRing C T hT) (isCompleteUltrametricRing_subring_of_isClosed hK _ (isClosed_coeffSubringSeries C T hT)) ⟨z, hz⟩ N ρ' hρ0 hρ1
    (fun j => by
      obtain ⟨v, hv, h, hn⟩ := h0 j
      exact ⟨⟨v, hv⟩, Subtype.ext h, hn⟩) h1 h2
  exact ⟨y.1, y.2, congrArg Subtype.val hy, hn⟩
end KT
end PadicSections.G.LocalCurveModels
