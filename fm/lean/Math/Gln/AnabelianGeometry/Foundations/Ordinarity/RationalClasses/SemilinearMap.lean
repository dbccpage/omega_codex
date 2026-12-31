import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.RiemannRochSpaces

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable {q : ℕ} {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem mul_frobenius_mem_lSp (m : FrobeniusModel q k F) {D : HDiv k F} {u : F}
    (hu : IsDivOf k F u (HDiv.push m.pi D - D)) {f : F} (hf : f ∈ LSp D) :
    u * m.pi.σ f ∈ LSp D := by
  have h := inL_sub_mul_of_inL_of_isDivOf (PadicSections.K.inL_push_apply m.pi (mem_lSp_iff_inL.1 hf)) hu
  rw [sub_sub_cancel] at h
  exact mem_lSp_iff_inL.2 h

noncomputable def TwistedFrobeniusMap (m : FrobeniusModel q k F) (D : HDiv k F) (u : F)
    (hu : IsDivOf k F u (HDiv.push m.pi D - D)) : LSp D →+ LSp D where
  toFun f := ⟨u * m.pi.σ f, mul_frobenius_mem_lSp m hu f.2⟩
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [mul_add]

variable (m : FrobeniusModel q k F) {D : HDiv k F} {u : F} (hu : IsDivOf k F u (HDiv.push m.pi D - D))

theorem twistedFrobeniusMap_val (f : LSp D) : (TwistedFrobeniusMap m D u hu f : F) = u * m.pi.σ f := rfl

theorem twistedFrobeniusMap_smul (c : k) (f : LSp D) :
    TwistedFrobeniusMap m D u hu (c • f) = c ^ (q ^ m.s) • TwistedFrobeniusMap m D u hu f := by
  ext
  simp only [twistedFrobeniusMap_val, SetLike.val_smul, Algebra.smul_def, map_mul, m.const]
  ring

theorem twistedFrobeniusMap_bij (hu0 : u ≠ 0) : Function.Bijective (TwistedFrobeniusMap m D u hu) := by
  constructor
  · intro f g h
    have := congrArg Subtype.val h
    simp only [twistedFrobeniusMap_val] at this
    exact Subtype.ext (m.pi.σ.injective (mul_left_cancel₀ hu0 this))
  · intro g
    have h1 : InL (HDiv.push m.pi D) (u⁻¹ * g) := by
      have := inL_sub_mul_of_inL_of_isDivOf (mem_lSp_iff_inL.1 g.2) (PadicSections.K.HyperellipticPrincipalDivisors.div_inv hu)
      rwa [sub_neg_eq_add, add_sub_cancel] at this
    have h2 := PadicSections.K.inL_push_apply m.pi.inv h1
    rw [hDiv_push_inv_push] at h2
    refine ⟨⟨m.pi.inv.σ (u⁻¹ * g), mem_lSp_iff_inL.2 h2⟩, ?_⟩
    ext
    rw [twistedFrobeniusMap_val]
    change u * m.pi.σ (m.pi.σ.symm (u⁻¹ * g)) = g
    rw [RingEquiv.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]

theorem twistedFrobeniusMap_div {f : LSp D} {E : HDiv k F} (hf : IsDivOf k F (f : F) E) :
    IsDivOf k F (TwistedFrobeniusMap m D u hu f : F) ((HDiv.push m.pi D - D) + HDiv.push m.pi E) :=
  PadicSections.K.HyperellipticPrincipalDivisors.div_mul hu (PadicSections.K.HyperellipticPrincipalDivisors.div_push m.pi hf)

end O
end PadicSections
