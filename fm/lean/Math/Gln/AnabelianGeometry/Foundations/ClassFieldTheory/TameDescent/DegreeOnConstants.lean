import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusGaloisGroup
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

def galoisRestrictConstants (f : ℕ) : HE.GK K →*
    (absDegE ka (HE.Cl K) f ≃ₐ[ka] absDegE ka (HE.Cl K) f) where
  toFun g :=
    { toFun := fun x => ⟨g x, by
        have hx := x.2
        rw [absDegE_mem] at hx ⊢
        rw [← map_pow, hx]⟩
      invFun := fun x => ⟨g.symm x, by
        have hx := x.2
        rw [absDegE_mem] at hx ⊢
        rw [← map_pow, hx]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp)
      commutes' := fun c => Subtype.ext (by
        show g (algebraMap ka (HE.Cl K) c) = algebraMap ka (HE.Cl K) c
        rw [IsScalarTower.algebraMap_apply ka K (HE.Cl K)]
        exact g.commutes _) }
  map_one' := by ext x; rfl
  map_mul' := by intro g h; ext x; rfl

def galoisDegreeMod {f : ℕ} (hf : 0 < f) : HE.GK K →* Multiplicative (ZMod f) :=
  (absDegPhiE ka (HE.Cl K) hf).symm.toMonoidHom.comp (galoisRestrictConstants ka K f)

theorem apply_eq_pow_card_pow_galoisDegreeMod {f : ℕ} (hf : 0 < f) (g : HE.GK K) {x : HE.Cl K}
    (hx : x ^ (Nat.card ka ^ f) = x) :
    g x = x ^ (Nat.card ka ^ (Multiplicative.toAdd (galoisDegreeMod ka K hf g)).val) := by
  have hxE : x ∈ absDegE ka (HE.Cl K) f := by rw [absDegE_mem]; exact hx
  have h := (absDegPhiE ka (HE.Cl K) hf).apply_symm_apply (galoisRestrictConstants ka K f g)
  have h2 := congrArg (fun σ => ((σ ⟨x, hxE⟩ : absDegE ka (HE.Cl K) f) : HE.Cl K)) h
  rw [absDegPhiE_apply, absDegFr_pow_apply] at h2
  exact h2.symm

theorem galoisDegreeMod_eq_ofAdd {f : ℕ} (hf : 0 < f) (g : HE.GK K) (j : ℕ)
    (hj : ∀ x : HE.Cl K, x ^ (Nat.card ka ^ f) = x → g x = x ^ (Nat.card ka ^ j)) :
    galoisDegreeMod ka K hf g = Multiplicative.ofAdd (j : ZMod f) := by
  have h : galoisRestrictConstants ka K f g =
      absDegPhiE ka (HE.Cl K) hf (Multiplicative.ofAdd (j : ZMod f)) := by
    ext x
    have hx := x.2
    rw [absDegE_mem] at hx
    rw [absDegPhiE_apply, absDegFr_pow_apply, toAdd_ofAdd, ZMod.val_natCast]
    show g x = _
    rw [hj _ hx]
    have := pow_pow_mul_eq_self_of_pow_pow_eq_self₉ hx (j / f)
    conv_lhs => rw [← Nat.div_add_mod j f, pow_add, pow_mul]
    rw [this]
  show (absDegPhiE ka (HE.Cl K) hf).symm (galoisRestrictConstants ka K f g) = _
  rw [h, MulEquiv.symm_apply_apply]

end FunctionFieldLFunctionRoots
end G
end PadicSections
