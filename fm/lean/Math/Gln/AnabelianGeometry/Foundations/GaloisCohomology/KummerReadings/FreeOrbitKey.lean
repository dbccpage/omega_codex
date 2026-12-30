import Mathlib

namespace PadicSections
namespace G

theorem key_eq_of_free_orbit {Ga A : Type} [CommGroup Ga] [MulAction Ga A] (g₁ u w : Ga)
    (a₂ a₂' a₁ a₁' : A) (h1 : a₁ = g₁ • a₂) (h1' : a₁' = g₁ • a₂') (hu : a₁' = u • a₁)
    (hw : a₂' = w • a₂) (hfree : ∀ g : Ga, g • a₂ = a₂ → g = 1) : u = w := by
  have h : (u * g₁) • a₂ = (w * g₁) • a₂ := by
    rw [mul_smul, mul_smul, ← h1, ← hu, h1', hw, smul_comm, h1]
  have h2 : ((w * g₁)⁻¹ * (u * g₁)) • a₂ = a₂ := by
    rw [mul_smul, h, ← mul_smul, inv_mul_cancel, one_smul]
  have := hfree _ h2
  rw [inv_mul_eq_one] at this
  exact (mul_right_cancel this).symm

theorem key_hom_eq_of_sup_eq_top {G' B : Type} [Group G'] [Group B] (f₁ f₂ : G' →* B) (V Nm : Subgroup G')
    (hV : ∀ v ∈ V, f₁ v = f₂ v) (hN : ∀ t ∈ Nm, f₁ t = f₂ t) (hs : Nm ⊔ V = ⊤) : f₁ = f₂ := by
  have hle : Nm ⊔ V ≤ MonoidHom.eqLocus f₁ f₂ := sup_le (fun t ht => hN t ht) (fun v hv => hV v hv)
  ext g
  exact hle (hs ▸ Subgroup.mem_top g)

end G
end PadicSections
