import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorDescent.AutomorphismAction

noncomputable section

namespace PadicSections
namespace G
namespace DivisorThetaGroup

open B V K UnramifiedGaloisCover DivisorAutomorphismAction

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

variable (F F') in
def phi : (F' ≃ₐ[F] F') →* MulAut F'ˣ where
  toFun σ := Units.mapEquiv σ.toRingEquiv.toMulEquiv
  map_one' := by ext u; rfl
  map_mul' σ τ := by ext u; rfl

theorem phi_apply (σ : F' ≃ₐ[F] F') (u : F'ˣ) : ((phi F F' σ u : F'ˣ) : F') = σ u := rfl

variable (k F) in
def DivisorPairGroup (M : HDiv k F') : Subgroup (F'ˣ ⋊[phi F F'] (F' ≃ₐ[F] F')) where
  carrier := {x | IsDivOf k F' (x.left : F') (HDiv.push (ConstantPreservingAut₄ x.right) M - M)}
  one_mem' := by
    show IsDivOf k F' ((1 : F'ˣ) : F') (HDiv.push (ConstantPreservingAut₄ (1 : F' ≃ₐ[F] F')) M - M)
    rw [div_push_one, sub_self, Units.val_one]
    exact fun V t _ => by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Units.val_mul, phi_apply]
    have h2 := isDivOf_mul hx (isDivOf_map x.right hy)
    convert h2 using 1
    rw [map_sub, div_push_mul]
    abel
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [SemidirectProduct.inv_left, SemidirectProduct.inv_right, phi_apply,
      Units.val_inv_eq_inv_val]
    have h2 := isDivOf_map x.right⁻¹ (isDivOf_inv hx)
    convert h2 using 1
    rw [neg_sub, map_sub, ← div_push_mul, inv_mul_cancel, div_push_one]

theorem mem_divisorPairGroup {M : HDiv k F'} (x : F'ˣ ⋊[phi F F'] (F' ≃ₐ[F] F')) :
    x ∈ DivisorPairGroup k F M ↔ IsDivOf k F' (x.left : F') (HDiv.push (ConstantPreservingAut₄ x.right) M - M) := Iff.rfl

variable (F) in
def iota (M : HDiv k F') : kˣ →* DivisorPairGroup k F M where
  toFun a := ⟨SemidirectProduct.inl (Units.map (algebraMap k F').toMonoidHom a), by
    rw [mem_divisorPairGroup, SemidirectProduct.left_inl, SemidirectProduct.right_inl, div_push_one, sub_self]
    exact isDivOf_const (a : k) a.ne_zero⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    simp

theorem iota_left (M : HDiv k F') (a : kˣ) :
    (((iota F M a).1.left : F'ˣ) : F') = algebraMap k F' a := rfl

theorem iota_right (M : HDiv k F') (a : kˣ) : (iota F M a).1.right = 1 := rfl

theorem iota_injective (M : HDiv k F') : Function.Injective (iota F M) := by
  intro a b hab
  have h := congrArg (fun x : DivisorPairGroup k F M => ((x.1.left : F'ˣ) : F')) hab
  simp only [iota_left] at h
  exact Units.ext ((algebraMap k F').injective h)

variable (F) in
def piE (M : HDiv k F') : DivisorPairGroup k F M →* (F' ≃ₐ[F] F') :=
  (SemidirectProduct.rightHom).comp (DivisorPairGroup k F M).subtype

theorem piE_apply_eq_right (M : HDiv k F') (x : DivisorPairGroup k F M) : piE F M x = x.1.right := rfl

theorem piE_iota_eq_one (M : HDiv k F') (a : kˣ) : piE F M (iota F M a) = 1 := rfl

theorem iota_comm (M : HDiv k F') (a : kˣ) (x : DivisorPairGroup k F M) :
    iota F M a * x = x * iota F M a := by
  apply Subtype.ext
  apply SemidirectProduct.ext
  · apply Units.ext
    show ((iota F M a).1.left : F') * ((phi F F' (iota F M a).1.right x.1.left : F'ˣ) : F') =
      (x.1.left : F') * ((phi F F' x.1.right (iota F M a).1.left : F'ˣ) : F')
    rw [phi_apply, phi_apply, iota_left, iota_right, ClPerf_keep]
    simp [mul_comm]
  · show (iota F M a).1.right * x.1.right = x.1.right * (iota F M a).1.right
    rw [iota_right, one_mul, mul_one]

theorem exists_eq_iota_of_piE_eq_one [IsAlgClosed k] (hF : IsFunField k F') (M : HDiv k F') (x : DivisorPairGroup k F M)
    (hx : piE F M x = 1) : ∃ a : kˣ, x = iota F M a := by
  have hd := (mem_divisorPairGroup x.1).1 x.2
  rw [piE_apply_eq_right] at hx
  rw [hx, div_push_one, sub_self] at hd
  obtain ⟨c, hc⟩ := PadicSections.K.RC0LowA_const hF hd
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact x.1.left.ne_zero hc
  refine ⟨Units.mk0 c hc0, ?_⟩
  apply Subtype.ext
  apply SemidirectProduct.ext
  · apply Units.ext
    rw [hc]
    rfl
  · rw [hx]
    rfl

variable (F) in
def lift {M : HDiv k F'} {h : (F' ≃ₐ[F] F') → F'} (hh : IsFam M h) (σ : F' ≃ₐ[F] F') :
    DivisorPairGroup k F M :=
  ⟨⟨Units.mk0 (h σ) (hh σ).1, σ⟩, (hh σ).2⟩

theorem lift_left {M : HDiv k F'} {h : (F' ≃ₐ[F] F') → F'} (hh : IsFam M h) (σ : F' ≃ₐ[F] F') :
    (((lift F hh σ).1.left : F'ˣ) : F') = h σ := rfl

theorem piE_lift {M : HDiv k F'} {h : (F' ≃ₐ[F] F') → F'} (hh : IsFam M h) (σ : F' ≃ₐ[F] F') :
    piE F M (lift F hh σ) = σ := rfl

theorem left_const [IsAlgClosed k] (hF : IsFunField k F') {M : HDiv k F'}
    {h : (F' ≃ₐ[F] F') → F'} (hh : IsFam M h) (x : DivisorPairGroup k F M) :
    ∃ a : k, a ≠ 0 ∧ ((x.1.left : F'ˣ) : F') = algebraMap k F' a * h x.1.right := by
  have hx := (mem_divisorPairGroup x.1).1 x.2
  have h0 := (hh x.1.right).1
  have hd := isDivOf_mul hx (isDivOf_inv (hh x.1.right).2)
  rw [add_neg_cancel] at hd
  obtain ⟨c, hc⟩ := PadicSections.K.RC0LowA_const hF hd
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact mul_ne_zero x.1.left.ne_zero (inv_ne_zero h0) hc
  refine ⟨c, hc0, ?_⟩
  rw [← hc]
  field_simp

end DivisorThetaGroup
end G
end PadicSections
