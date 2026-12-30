import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ResidueMapLocalExtension

variable {L M : Type} [Field L] [Field M] [Algebra L M]

theorem mem_w {Ot : ValuationSubring L} {w : ValuationSubring M}
    (hw : w.comap (algebraMap L M) = Ot) {f : L} (hf : f ∈ Ot) : algebraMap L M f ∈ w := by
  subst hw; exact hf

theorem mem_O {Ot : ValuationSubring L} {w : ValuationSubring M}
    (hw : w.comap (algebraMap L M) = Ot) {f : L} (hf : algebraMap L M f ∈ w) : f ∈ Ot := by
  subst hw; exact hf

def phi (Ot : ValuationSubring L) (w : ValuationSubring M)
    (hw : w.comap (algebraMap L M) = Ot) : Ot →+* w where
  toFun x := ⟨algebraMap L M x, mem_w hw x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem phi_coe (Ot : ValuationSubring L) (w : ValuationSubring M)
    (hw : w.comap (algebraMap L M) = Ot) (x : Ot) :
    ((phi Ot w hw x : w) : M) = algebraMap L M x := rfl

theorem isLocalHom_phi (Ot : ValuationSubring L) (w : ValuationSubring M)
    (hw : w.comap (algebraMap L M) = Ot) : IsLocalHom (phi Ot w hw) := by
  constructor
  intro x hx
  obtain ⟨v, hv⟩ := hx
  have h0 : ((v : w) : M) * (((v⁻¹ : wˣ) : w) : M) = 1 := by
    have := congrArg (fun z : w => (z : M)) v.mul_inv
    exact this
  have h1 : algebraMap L M x * (((v⁻¹ : wˣ) : w) : M) = 1 := by
    rw [← phi_coe Ot w hw, ← hv]; exact h0
  have hx0 : (x : L) ≠ 0 := by
    intro hz; rw [hz, map_zero, zero_mul] at h1; exact zero_ne_one h1
  have h2 : (((v⁻¹ : wˣ) : w) : M) = algebraMap L M ((x : L)⁻¹) := by
    rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right h1
  have h3 : (x : L)⁻¹ ∈ Ot := mem_O hw (h2 ▸ ((v⁻¹ : wˣ) : w).2)
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, h3⟩, Subtype.ext (by
    show (x : L) * (x : L)⁻¹ = (1 : L); exact mul_inv_cancel₀ hx0)⟩

end ResidueMapLocalExtension
end G
end PadicSections
