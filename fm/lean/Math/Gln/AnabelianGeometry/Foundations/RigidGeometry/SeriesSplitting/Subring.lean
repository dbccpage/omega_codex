import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesSplitting.Lemmas
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

section C
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] (D : PolarGapData r O) (L : Lr r S K)
  (ι : O →+* S) (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (hL1 : L1)

omit [NormedCommRing O] in
theorem co_eq_zero_of_polar_eq_zero_of_neg {x : K} (hx : po (L.co x) = 0) (j : Fin (r + 1)) (i : ℤ) (hi : i < 0) : L.co x j i = 0 := by
  have := congrFun hx (j, (-i - 1).toNat)
  unfold po at this
  have e : -((((-i - 1).toNat : ℕ) : ℤ) + 1) = i := by omega
  dsimp only at this
  rw [e] at this
  simpa using this

include hL1 in
omit [NormedCommRing O] in
def PolarFreeSubring : Subring K where
  carrier := {x | po (L.co x) = 0}
  mul_mem' {x y} hx hy := ((hL1 r S K L).2.2.1 x y 0 0 hx hy (by simp)).1
  one_mem' := by
    show po (L.co 1) = 0
    funext p; unfold po; rw [← map_one L.c, L.cs]; exact if_neg (by omega)
  add_mem' {x y} hx hy := by
    show po (L.co (x + y)) = 0
    have h1 := congrFun hx; have h2 := congrFun hy
    funext p; have a1 := h1 p; have a2 := h2 p
    unfold po at a1 a2 ⊢; simp only [Pi.zero_apply] at a1 a2 ⊢
    rw [map_add, Pi.add_apply, Pi.add_apply, a1, a2, add_zero]
  zero_mem' := by show po (L.co 0) = 0; funext p; simp [po]
  neg_mem' {x} hx := by
    show po (L.co (-x)) = 0
    have h1 := congrFun hx
    funext p; have a1 := h1 p
    unfold po at a1 ⊢; simp only [Pi.zero_apply] at a1 ⊢
    rw [map_neg, Pi.neg_apply, Pi.neg_apply, a1, neg_zero]

omit [NormedCommRing O] in
theorem continuous_laurentCoeff (j : Fin (r + 1)) (n : ℤ) : Continuous fun x : K => L.co x j n :=
  AddMonoidHomClass.continuous_of_bound ((Pi.evalAddMonoidHom _ n).comp ((Pi.evalAddMonoidHom _ j).comp L.co)) 1
    fun x => by simpa using norm_co_le_norm L x j n

omit [NormedCommRing O] in
theorem isClosed_polarFreeSubring : IsClosed (PolarFreeSubring L hL1 : Set K) := by
  have e : (PolarFreeSubring L hL1 : Set K) = ⋂ p : PolarIndex r, {x | L.co x p.1 (-(p.2 + 1)) = 0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    show po (L.co x) = 0 ↔ _
    rw [funext_iff]; rfl
  rw [e]
  exact isClosed_iInter fun p => isClosed_eq (continuous_laurentCoeff L p.1 _) continuous_const

include hι

omit hL1 in
def GapPartCoeff (x : K) : LaurentCoefficientFamily r S :=
  fun j n => if n < 0 ∧ (j, (-n - 1).toNat) ∈ D.Γ then L.co (x - PolarProjection D L ι hι x) j n else 0

omit hL1 in
theorem norm_gapPartCoeff_le (x : K) (j : Fin (r + 1)) (n : ℤ) : ‖GapPartCoeff D L ι hι x j n‖ ≤ ‖x - PolarProjection D L ι hι x‖ := by
  unfold GapPartCoeff; split_ifs
  · exact norm_co_le_norm L _ j n
  · simp

omit hL1 in
theorem tendsto_gapPartCoeff_atBot (x : K) (j : Fin (r + 1)) : Tendsto (GapPartCoeff D L ι hι x j) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (GapLowerBound D)] with n hn
  unfold GapPartCoeff
  rw [if_neg]
  rintro ⟨-, h⟩
  unfold GapLowerBound at hn
  have : (-n - 1).toNat ≤ D.Γ.sup fun q => q.2 := Finset.le_sup (f := fun q : PolarIndex r => q.2) h
  omega

omit hL1 in
theorem gapPartCoeff_add (x y : K) (j : Fin (r + 1)) (n : ℤ) :
    GapPartCoeff D L ι hι (x + y) j n = GapPartCoeff D L ι hι x j n + GapPartCoeff D L ι hι y j n := by
  unfold GapPartCoeff; split_ifs
  · simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply]; ring
  · simp

omit hL1 in
def GapPart : K →+ K where
  toFun x := L.of (GapPartCoeff D L ι hι x)
  map_zero' := laurent_ext_coeff L fun j n => by
    rw [co_of_eq_of_bounded_of_tendsto L ⟨_, norm_gapPartCoeff_le D L ι hι 0⟩ (tendsto_gapPartCoeff_atBot D L ι hι 0), map_zero]
    simp [GapPartCoeff]
  map_add' x y := laurent_ext_coeff L fun j n => by
    rw [map_add, Pi.add_apply, Pi.add_apply, co_of_eq_of_bounded_of_tendsto L ⟨_, norm_gapPartCoeff_le D L ι hι _⟩ (tendsto_gapPartCoeff_atBot D L ι hι _),
      co_of_eq_of_bounded_of_tendsto L ⟨_, norm_gapPartCoeff_le D L ι hι _⟩ (tendsto_gapPartCoeff_atBot D L ι hι _),
      co_of_eq_of_bounded_of_tendsto L ⟨_, norm_gapPartCoeff_le D L ι hι _⟩ (tendsto_gapPartCoeff_atBot D L ι hι _)]
    exact gapPartCoeff_add D L ι hι x y j n

omit hL1 in
theorem co_gapPart (x : K) (j : Fin (r + 1)) (n : ℤ) : L.co (GapPart D L ι hι x) j n = GapPartCoeff D L ι hι x j n := by
  show L.co (L.of _) j n = _
  rw [co_of_eq_of_bounded_of_tendsto L ⟨_, norm_gapPartCoeff_le D L ι hι x⟩ (tendsto_gapPartCoeff_atBot D L ι hι x)]
end C
end PadicSections.G.LocalCurveModels
