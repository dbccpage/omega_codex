import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section KT
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
  (T : Subring S) (hT : IsClosed (T : Set S))

theorem continuous_seriesCoeff (j : Fin (r + 1)) (n : ℤ) : Continuous fun x : K => C.co x j n := by
  refine (LipschitzWith.of_dist_le_mul fun x y => ?_).continuous (K := 1)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  have h := (C.nr (x - y) ‖x - y‖ (norm_nonneg _)).1 le_rfl j n
  rwa [map_sub, Pi.sub_apply, Pi.sub_apply] at h

include hT in
theorem mem_closedSubring_of_hasSum {ι : Type} {f : ι → S} {s : S} (h : HasSum f s) (hf : ∀ i, f i ∈ T) : s ∈ T :=
  hT.mem_of_tendsto h (Eventually.of_forall fun _ => T.sum_mem fun i _ => hf i)

def CoeffSubringSeries : Subring K where
  carrier := {x | ∀ j n, C.co x j n ∈ T}
  mul_mem' {x y} hx hy j n := mem_closedSubring_of_hasSum T hT (C.mu x y j n) fun i => T.mul_mem (hx j i) (hy j (n - i))
  one_mem' j n := by
    rw [← map_one C.c, C.cs]; split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  add_mem' {x y} hx hy j n := by
    rw [map_add]; exact T.add_mem (hx j n) (hy j n)
  zero_mem' j n := by rw [map_zero]; exact T.zero_mem
  neg_mem' {x} hx j n := by rw [map_neg]; exact T.neg_mem (hx j n)

theorem mem_coeffSubringSeries {x : K} : x ∈ CoeffSubringSeries C T hT ↔ ∀ j n, C.co x j n ∈ T := Iff.rfl

theorem isClosed_coeffSubringSeries : IsClosed (CoeffSubringSeries C T hT : Set K) := by
  have : (CoeffSubringSeries C T hT : Set K) = ⋂ j, ⋂ n, (fun x => C.co x j n) ⁻¹' (T : Set S) := by
    ext x; simp [mem_coeffSubringSeries]
  rw [this]
  exact isClosed_iInter fun j => isClosed_iInter fun n => hT.preimage (continuous_seriesCoeff C j n)

theorem splitting_b_b (x : K) : C.b (C.b x) = C.b x := by
  simpa using (C.sp x).2.2.2.2.2.2.2.2 1 C.B.one_mem

theorem splitting_b_mem_B_and_co_zero (x : K) : C.b x ∈ C.B ∧ C.co (C.b x) 0 0 = 0 := ((C.ft _).2.2.1).1 (splitting_b_b C x)

theorem splitting_h_h (x : K) : C.h (C.h x) = C.h x := by
  have hs := (C.sp x).1
  have e : C.h x = x - C.a x - C.b x := by linear_combination hs
  have ha : C.a (C.h x) = 0 := by
    rw [e, map_sub, map_sub, (C.sp x).2.2.2.2.2.1, (C.sp x).2.2.2.2.2.2.1]; abel
  have hb : C.b (C.h x) = 0 := by
    rw [e, map_sub, map_sub, (C.sp x).2.2.2.2.2.2.2.1, splitting_b_b]; abel
  have := (C.sp (C.h x)).1
  rw [ha, hb, zero_add, zero_add] at this
  exact this

theorem coeff_h_eq_zero_and_po_eq_zero (x : K) : (∀ j, ∀ i ≥ (0 : ℤ), C.co (C.h x) j i = 0) ∧ ∀ p ∉ D.Γ, po (C.co (C.h x)) p = 0 :=
  ((C.ft _).2.2.2).1 (splitting_h_h C x)

theorem po_coeff_a_eq_of_not_mem (x : K) (p : PolarIndex r) (hp : p ∉ D.Γ) : po (C.co (C.a x)) p = po (C.co x) p := by
  have hs := congrArg (fun y => po (C.co y) p) (C.sp x).1
  have hb := congrFun (((C.ft _).2.1).1 (splitting_b_mem_B_and_co_zero C x).1) p
  have hh := (coeff_h_eq_zero_and_po_eq_zero C x).2 p hp
  simp only [po, map_add, Pi.add_apply, Pi.zero_apply] at hs hb hh ⊢
  linear_combination hs - hb - hh

theorem a_mem_coeffSubringSeries (hι : ∀ o, C.ι o ∈ T) {x : K} (hx : x ∈ CoeffSubringSeries C T hT) : C.a x ∈ CoeffSubringSeries C T hT := by
  intro j n
  have hA : C.a x ∈ C.A := ((C.sp _).2.2.2.1).2 ((C.sp x).2.2.2.2.2.1)
  have hsum := ((C.ft _).1.1 hA) j n
  have h1 : C.co (C.a x) j n - (if n = 0 then C.co (C.a x) 0 0 else 0) ∈ T := mem_closedSubring_of_hasSum T hT hsum fun p => by
    by_cases hp : p ∈ D.Γ
    · rw [(D.ec p).1 hp]; simp
    · rw [po_coeff_a_eq_of_not_mem C x p hp]; exact T.mul_mem (hx _ _) (hι _)
  have h0 : C.co (C.a x) 0 0 ∈ T := by
    have hs := congrArg (fun y => C.co y 0 0) (C.sp x).1
    simp only [map_add, Pi.add_apply] at hs
    have hb := (splitting_b_mem_B_and_co_zero C x).2
    have hh := (coeff_h_eq_zero_and_po_eq_zero C x).1 0 0 le_rfl
    have e : C.co (C.a x) 0 0 = C.co x 0 0 := by linear_combination hs - hb - hh
    rw [e]; exact hx 0 0
  have h2 : (if n = 0 then C.co (C.a x) 0 0 else 0) ∈ T := by
    split_ifs
    · exact h0
    · exact T.zero_mem
  simpa using T.add_mem h1 h2

theorem h_mem_coeffSubringSeries (hι : ∀ o, C.ι o ∈ T) {x : K} (hx : x ∈ CoeffSubringSeries C T hT) : C.h x ∈ CoeffSubringSeries C T hT := by
  intro j i
  by_cases hi : 0 ≤ i
  · rw [(coeff_h_eq_zero_and_po_eq_zero C x).1 j i hi]; exact T.zero_mem
  · have hs := congrArg (fun y => C.co y j i) (C.sp x).1
    simp only [map_add, Pi.add_apply] at hs
    have hb : C.co (C.b x) j i = 0 := by
      have h3 := congrFun (((C.ft _).2.1).1 (splitting_b_mem_B_and_co_zero C x).1) (j, (-i - 1).toNat)
      simp only [po, Pi.zero_apply] at h3
      have e : i = -(((-i - 1).toNat : ℤ) + 1) := by omega
      rw [e]; exact h3
    have e : C.co (C.h x) j i = C.co x j i - C.co (C.a x) j i := by linear_combination hs - hb
    rw [e]; exact T.sub_mem (hx j i) (a_mem_coeffSubringSeries C T hT hι hx j i)

theorem b_mem_coeffSubringSeries (hι : ∀ o, C.ι o ∈ T) {x : K} (hx : x ∈ CoeffSubringSeries C T hT) : C.b x ∈ CoeffSubringSeries C T hT := by
  have e : C.b x = x - C.a x - C.h x := by linear_combination (C.sp x).1
  rw [e]; exact Subring.sub_mem _ (Subring.sub_mem _ hx (a_mem_coeffSubringSeries C T hT hι hx)) (h_mem_coeffSubringSeries C T hT hι hx)

def CoeffSubringSplitting (hι : ∀ o, C.ι o ∈ T) : Ce (CoeffSubringSeries C T hT) where
  A := C.A.comap (CoeffSubringSeries C T hT).subtype
  B := C.B.comap (CoeffSubringSeries C T hT).subtype
  a := { toFun := fun x => ⟨C.a x, a_mem_coeffSubringSeries C T hT hι x.2⟩, map_zero' := Subtype.ext (map_zero _), map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  b := { toFun := fun x => ⟨C.b x, b_mem_coeffSubringSeries C T hT hι x.2⟩, map_zero' := Subtype.ext (map_zero _), map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  h := { toFun := fun x => ⟨C.h x, h_mem_coeffSubringSeries C T hT hι x.2⟩, map_zero' := Subtype.ext (map_zero _), map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  um := by
    have := C.um.2.1
    refine ⟨⟨fun x y z => @IsUltrametricDist.dist_triangle_max K _ C.um.1 x y z⟩, (isClosed_coeffSubringSeries C T hT).completeSpace_coe, C.um.2.2.1,
      C.um.2.2.2.preimage continuous_subtype_val⟩
  sp x := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := C.sp x.1
    refine ⟨Subtype.ext h1, h2, h3, ⟨fun h => Subtype.ext (h4.1 h), fun h => h4.2 (congrArg Subtype.val h)⟩,
      ⟨fun h => ⟨Subtype.ext (h5.1 h).1, (h5.1 h).2⟩, fun h => h5.2 ⟨congrArg Subtype.val h.1, h.2⟩⟩,
      Subtype.ext h6, Subtype.ext h7, Subtype.ext h8, fun y hy => Subtype.ext (h9 y.1 hy)⟩

theorem mem_coeffSubringSplitting_A (hι : ∀ o, C.ι o ∈ T) (x : CoeffSubringSeries C T hT) : x ∈ (CoeffSubringSplitting C T hT hι).A ↔ x.1 ∈ C.A := Iff.rfl
theorem mem_coeffSubringSplitting_B (hι : ∀ o, C.ι o ∈ T) (x : CoeffSubringSeries C T hT) : x ∈ (CoeffSubringSplitting C T hT hι).B ↔ x.1 ∈ C.B := Iff.rfl
theorem coe_coeffSubringSplitting_a (hι : ∀ o, C.ι o ∈ T) (x : CoeffSubringSeries C T hT) : ((CoeffSubringSplitting C T hT hι).a x).1 = C.a x.1 := rfl
theorem coe_coeffSubringSplitting_b (hι : ∀ o, C.ι o ∈ T) (x : CoeffSubringSeries C T hT) : ((CoeffSubringSplitting C T hT hι).b x).1 = C.b x.1 := rfl
theorem coe_coeffSubringSplitting_h (hι : ∀ o, C.ι o ∈ T) (x : CoeffSubringSeries C T hT) : ((CoeffSubringSplitting C T hT hι).h x).1 = C.h x.1 := rfl
end KT
end PadicSections.G.LocalCurveModels
