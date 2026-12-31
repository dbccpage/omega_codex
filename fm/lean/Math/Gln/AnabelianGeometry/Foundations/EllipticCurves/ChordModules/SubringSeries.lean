import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LaurentUnitCriterion
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
  (T : Subring S) (hT : IsClosed (T : Set S))

def SubringBoundedLaurentRing : Lr r T (CoeffSubringSeries C T hT) where
  co := { toFun := fun x j n => ⟨C.co x.1 j n, x.2 j n⟩
          map_zero' := by funext j n; apply Subtype.ext; simp
          map_add' := by intro x y; funext j n; apply Subtype.ext; simp }
  c := { toFun := fun s => ⟨C.c s, fun j n => by
            rw [C.cs]; split_ifs
            · exact s.2
            · exact T.zero_mem⟩
         map_one' := by apply Subtype.ext; simp
         map_mul' := by intro x y; apply Subtype.ext; simp
         map_zero' := by apply Subtype.ext; simp
         map_add' := by intro x y; apply Subtype.ext; simp }
  ul := by
    haveI := C.ul.1
    haveI := C.ul.2.1
    exact ⟨IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (fun x y => IsUltrametricDist.norm_add_le_max (x : S) (y : S)), hT.completeSpace_coe, C.ul.2.2⟩
  nr := fun x ρ hρ => C.nr x.1 ρ hρ
  rg := by
    intro f
    constructor
    · rintro ⟨x, rfl⟩
      have h := (C.rg (C.co x.1)).1 ⟨x.1, rfl⟩
      exact ⟨h.1, fun j => tendsto_subtype_rng.2 (h.2 j)⟩
    · rintro ⟨hb, ht⟩
      obtain ⟨x, hx⟩ := (C.rg (fun j i => (f j i : S))).2 ⟨hb, fun j => tendsto_subtype_rng.1 (ht j)⟩
      refine ⟨⟨x, fun j n => by rw [hx]; exact (f j n).2⟩, ?_⟩
      funext j n
      apply Subtype.ext
      exact congrFun (congrFun hx j) n
  mu := fun x y j n => (Topology.IsInducing.hasSum_iff (g := T.subtype) Topology.IsInducing.subtypeVal _ _).1
    (C.mu x.1 y.1 j n)
  cs := fun s j i => by
    apply Subtype.ext
    show C.co (C.c s) j i = _
    rw [C.cs]
    split_ifs <;> simp

theorem coe_subringBoundedLaurentRing_coeff (x : CoeffSubringSeries C T hT) (j : Fin (r + 1)) (n : ℤ) :
    ((SubringBoundedLaurentRing C T hT).co x j n : S) = C.co x.1 j n := rfl

theorem isCompleteUltrametricRing_subring_series : IsCompleteUltrametricRing (CoeffSubringSeries C T hT) := by
  haveI := C.um.1
  haveI := C.um.2.1
  exact ⟨IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (fun x y => IsUltrametricDist.norm_add_le_max (x : K) (y : K)),
    (isClosed_coeffSubringSeries C T hT).completeSpace_coe, C.um.2.2.1⟩

theorem exists_inv_mem_subring_series_of_leading (z : K) (hz : z ∈ CoeffSubringSeries C T hT) (N : Fin (r + 1) → ℤ) (ρ' : ℝ) (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1)
    (h0 : ∀ j, ∃ v ∈ T, C.co z j (N j) * v = 1 ∧ ‖v‖ ≤ 1) (h1 : ∀ j i, ‖C.co z j i‖ ≤ 1)
    (h2 : ∀ j i, i < N j → ‖C.co z j i‖ ≤ ρ') : ∃ y ∈ CoeffSubringSeries C T hT, z * y = 1 ∧ ‖y‖ ≤ 1 := by
  obtain ⟨y, hy, hyn⟩ := exists_inv_of_unit_leading_coeff (SubringBoundedLaurentRing C T hT) (isCompleteUltrametricRing_subring_series C T hT) ⟨z, hz⟩ N ρ' hρ0 hρ1
    (fun j => by
      obtain ⟨v, hvT, hv, hvn⟩ := h0 j
      exact ⟨⟨v, hvT⟩, Subtype.ext hv, hvn⟩)
    (fun j i => h1 j i) (fun j i hi => h2 j i hi)
  exact ⟨y.1, y.2, congrArg Subtype.val hy, hyn⟩

theorem coe_discMonomial_subring (m : Fin (r + 1) → ℤ) :
    (DiscMonomial₃ (SubringBoundedLaurentRing C T hT) m).1 = DiscMonomial₃ C.toLr m := by
  apply laurent_eq_of_coeff_eq C.toLr
  funext j n
  have h1 := congrFun (congrFun (coeff_discMonomial₄ (SubringBoundedLaurentRing C T hT) m) j) n
  have h2 := congrFun (congrFun (coeff_discMonomial₄ C.toLr m) j) n
  rw [← coe_subringBoundedLaurentRing_coeff] at *
  show C.co _ j n = C.co _ j n
  rw [← coe_subringBoundedLaurentRing_coeff, h1, h2]
  simp only [Pi.single_apply]
  split_ifs <;> rfl
end D

end PadicSections.G.LocalCurveModels
