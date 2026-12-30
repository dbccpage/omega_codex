import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

namespace PadicSections
namespace B

section Grp
variable {F : Type} [Group F] {Γ : Type} [Group Γ]

theorem mulAut_hom_inv_apply_apply₂ (α : Γ →* MulAut F) (g : Γ) (y : F) : α g⁻¹ (α g y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

theorem mulAut_hom_apply_inv_apply₂ (α : Γ →* MulAut F) (g : Γ) (y : F) : α g (α g⁻¹ y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

theorem cocycle_apply_one (α : Γ →* MulAut F) (c : Γ → F) (hc : IsCocycle α c) : c 1 = 1 := by
  have h := hc 1 1
  rw [mul_one, map_one, MulAut.one_apply] at h
  exact mul_eq_left.mp h.symm

theorem isCocycle_apply_inv (α : Γ →* MulAut F) (c : Γ → F) (hc : IsCocycle α c) (g : Γ) :
    c g⁻¹ = α g⁻¹ (c g)⁻¹ := by
  have h := hc g⁻¹ g
  rw [inv_mul_cancel, cocycle_apply_one α c hc] at h
  rw [map_inv]
  exact eq_inv_of_mul_eq_one_left h.symm

theorem contact_inv (α : Γ →* MulAut F) (c : Γ → F) (hc : IsCocycle α c) (g : Γ)
    (f : F) (hf : c g = dev α g f) : c g⁻¹ = dev α g⁻¹ f := by
  rw [isCocycle_apply_inv α c hc, hf]
  simp only [dev, mul_inv_rev, inv_inv, map_mul, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_apply]

theorem contact_pow (α : Γ →* MulAut F) (c : Γ → F) (hc : IsCocycle α c) (g : Γ)
    (f : F) (hf : c g = dev α g f) (n : ℕ) : c (g ^ n) = dev α (g ^ n) f := by
  induction n with
  | zero => simp [dev, cocycle_apply_one α c hc]
  | succ n ih =>
    rw [pow_succ, hc, ih, hf]
    simp only [dev, map_mul, map_inv, MulAut.mul_apply]
    group

theorem contact_zpow (α : Γ →* MulAut F) (c : Γ → F) (hc : IsCocycle α c) (g : Γ)
    (hg : Contact α c g) (n : ℤ) : Contact α c (g ^ n) := by
  obtain ⟨f, hf⟩ := hg
  refine ⟨f, ?_⟩
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact contact_pow α c hc g f hf n
  | negSucc n =>
    rw [zpow_negSucc]
    exact contact_inv α c hc _ f (contact_pow α c hc g f hf (n + 1))

theorem contact_conj (α : Γ →* MulAut F) (c : Γ → F) (hc : IsCocycle α c) (g τ : Γ)
    (hg : Contact α c g) : Contact α c (τ * g * τ⁻¹) := by
  obtain ⟨f, hf⟩ := hg
  refine ⟨α τ f * (c τ)⁻¹, ?_⟩
  rw [hc, hc, hf, isCocycle_apply_inv α c hc]
  simp only [dev, map_mul, map_inv, MulAut.mul_apply, mul_inv_rev, inv_inv, MulAut.inv_apply,
    MulEquiv.symm_apply_apply]
  group

end Grp
end B
end PadicSections
