import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.PointwiseAction

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {Nb Om : ℕ → Type} [∀ i, Field (Nb i)] [∀ i, Field (Om i)]
  [∀ i, Algebra (Nb i) (Om i)]
  {M : ∀ i, IntermediateField (Nb i) (Om i)} {dg : ∀ i, Om i → ℕ}
  {G : Type} [Group G] (φ : ∀ i, G → (M i ≃ₐ[Nb i] M i))

theorem ultraproduct_mk_add {R : ℕ → Type} [∀ i, CommRing (R i)] (f f' : ∀ i, R i) :
    mk U (f + f') = mk U f + mk U f' := map_add _ _ _
theorem ultraproduct_mk_mul {R : ℕ → Type} [∀ i, CommRing (R i)] (f f' : ∀ i, R i) :
    mk U (f * f') = mk U f * mk U f' := map_mul _ _ _
theorem ultraproduct_mk_zero {R : ℕ → Type} [∀ i, CommRing (R i)] :
    mk U (0 : ∀ i, R i) = 0 := map_zero _
theorem ultraproduct_mk_one {R : ℕ → Type} [∀ i, CommRing (R i)] :
    mk U (1 : ∀ i, R i) = 1 := map_one _

theorem eventually_map_one_of_map_mul (hφ : ∀ᶠ i in (U : Filter ℕ), ∀ g h, φ i (g * h) = φ i g * φ i h) :
    ∀ᶠ i in (U : Filter ℕ), φ i 1 = 1 := by
  filter_upwards [hφ] with i hm
  have h := hm 1 1
  rw [one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

variable (R0 : Subfield (UP U Om)) (hR : (R0 : Set (UP U Om)) = BoundedDegreeGerms (U := U) M dg)
  (hinv : ∀ᶠ i in (U : Filter ℕ), ∀ (σ : M i ≃ₐ[Nb i] M i) (y : M i),
      dg i ((σ y : M i) : Om i) = dg i (y : Om i))
  (hφ : ∀ᶠ i in (U : Filter ℕ), ∀ g h, φ i (g * h) = φ i g * φ i h)

def GermMulSemiringAction : MulSemiringAction G R0 where
  smul := GermSMul φ R0 hR hinv
  one_smul x := by
    apply Subtype.ext
    obtain ⟨h1, _, hx⟩ := germRepresentative_spec R0 hR x
    show (GermSMul φ R0 hR hinv 1 x : UP U Om) = x
    rw [germSMul_spec φ R0 hR hinv 1 x _ hx, hx, ultraproduct_mk_eq_mk_iff]
    filter_upwards [h1, eventually_map_one_of_map_mul φ hφ] with i hi h1i
    rw [germSequenceAction_of M φ 1 _ i hi, h1i]; rfl
  mul_smul g h x := by
    apply Subtype.ext
    obtain ⟨h1, _, hx⟩ := germRepresentative_spec R0 hR x
    show (GermSMul φ R0 hR hinv (g * h) x : UP U Om) =
      (GermSMul φ R0 hR hinv g (GermSMul φ R0 hR hinv h x) : UP U Om)
    have hx' := germSMul_spec φ R0 hR hinv h x _ hx
    rw [germSMul_spec φ R0 hR hinv (g * h) x _ hx, germSMul_spec φ R0 hR hinv g _ _ hx',
      ultraproduct_mk_eq_mk_iff]
    filter_upwards [h1, hφ] with i hi hm
    have hmem := germSequenceAction_mem M φ h _ i hi
    rw [germSequenceAction_of M φ (g * h) _ i hi, germSequenceAction_of M φ g _ i hmem]
    have e : (⟨GermSequenceAction M φ h (GermRepresentative R0 hR x) i, hmem⟩ : M i) =
        φ i h ⟨GermRepresentative R0 hR x i, hi⟩ := Subtype.ext (germSequenceAction_of M φ h _ i hi)
    rw [e, hm, AlgEquiv.mul_apply]
  smul_zero g := by
    apply Subtype.ext
    have h0 : ((0 : R0) : UP U Om) = mk U 0 := ultraproduct_mk_zero.symm
    show (GermSMul φ R0 hR hinv g 0 : UP U Om) = 0
    rw [germSMul_spec φ R0 hR hinv g 0 _ h0, ← ultraproduct_mk_zero (U := U), ultraproduct_mk_eq_mk_iff]
    refine Filter.Eventually.of_forall fun i => ?_
    rw [germSequenceAction_of M φ g _ i (zero_mem _)]
    have e : (⟨(0 : ∀ i, Om i) i, zero_mem (M i)⟩ : M i) = 0 := rfl
    rw [e, map_zero]; rfl
  smul_add g x y := by
    apply Subtype.ext
    obtain ⟨hx1, _, hx⟩ := germRepresentative_spec R0 hR x
    obtain ⟨hy1, _, hy⟩ := germRepresentative_spec R0 hR y
    have hxy : ((x + y : R0) : UP U Om) = mk U (GermRepresentative R0 hR x + GermRepresentative R0 hR y) := by
      rw [ultraproduct_mk_add, ← hx, ← hy]; rfl
    show (GermSMul φ R0 hR hinv g (x + y) : UP U Om) =
      (GermSMul φ R0 hR hinv g x : UP U Om) + (GermSMul φ R0 hR hinv g y : UP U Om)
    rw [germSMul_spec φ R0 hR hinv g _ _ hxy, germSMul_spec φ R0 hR hinv g _ _ hx,
      germSMul_spec φ R0 hR hinv g _ _ hy, ← ultraproduct_mk_add, ultraproduct_mk_eq_mk_iff]
    filter_upwards [hx1, hy1] with i hi hj
    rw [Pi.add_apply, germSequenceAction_of M φ g _ i (add_mem hi hj), germSequenceAction_of M φ g _ i hi,
      germSequenceAction_of M φ g _ i hj]
    have e : (⟨(GermRepresentative R0 hR x + GermRepresentative R0 hR y) i, add_mem hi hj⟩ : M i) =
        ⟨GermRepresentative R0 hR x i, hi⟩ + ⟨GermRepresentative R0 hR y i, hj⟩ := rfl
    rw [e, map_add]; rfl
  smul_one g := by
    apply Subtype.ext
    have h0 : ((1 : R0) : UP U Om) = mk U 1 := ultraproduct_mk_one.symm
    show (GermSMul φ R0 hR hinv g 1 : UP U Om) = 1
    rw [germSMul_spec φ R0 hR hinv g 1 _ h0, ← ultraproduct_mk_one (U := U), ultraproduct_mk_eq_mk_iff]
    refine Filter.Eventually.of_forall fun i => ?_
    rw [germSequenceAction_of M φ g _ i (one_mem _)]
    have e : (⟨(1 : ∀ i, Om i) i, one_mem (M i)⟩ : M i) = 1 := rfl
    rw [e, map_one]; rfl
  smul_mul g x y := by
    apply Subtype.ext
    obtain ⟨hx1, _, hx⟩ := germRepresentative_spec R0 hR x
    obtain ⟨hy1, _, hy⟩ := germRepresentative_spec R0 hR y
    have hxy : ((x * y : R0) : UP U Om) = mk U (GermRepresentative R0 hR x * GermRepresentative R0 hR y) := by
      rw [ultraproduct_mk_mul, ← hx, ← hy]; rfl
    show (GermSMul φ R0 hR hinv g (x * y) : UP U Om) =
      (GermSMul φ R0 hR hinv g x : UP U Om) * (GermSMul φ R0 hR hinv g y : UP U Om)
    rw [germSMul_spec φ R0 hR hinv g _ _ hxy, germSMul_spec φ R0 hR hinv g _ _ hx,
      germSMul_spec φ R0 hR hinv g _ _ hy, ← ultraproduct_mk_mul, ultraproduct_mk_eq_mk_iff]
    filter_upwards [hx1, hy1] with i hi hj
    rw [Pi.mul_apply, germSequenceAction_of M φ g _ i (mul_mem hi hj), germSequenceAction_of M φ g _ i hi,
      germSequenceAction_of M φ g _ i hj]
    have e : (⟨(GermRepresentative R0 hR x * GermRepresentative R0 hR y) i, mul_mem hi hj⟩ : M i) =
        ⟨GermRepresentative R0 hR x i, hi⟩ * ⟨GermRepresentative R0 hR y i, hj⟩ := rfl
    rw [e, map_mul]; rfl

end UltralimitFunctionField
end G
end PadicSections
