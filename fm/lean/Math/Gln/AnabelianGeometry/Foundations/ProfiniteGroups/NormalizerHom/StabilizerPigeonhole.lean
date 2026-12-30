import Mathlib

namespace PadicSections
namespace G

theorem map_sum_pow_ne_of_notMem_zpowers {Γ A : Type} [Group Γ] {r : ℕ} [Fact r.Prime] [AddCommGroup A]
    [Module (ZMod r) A] (ρ : Γ →* (A ≃ₗ[ZMod r] A)) (e : A)
    (hind : LinearIndependent (ZMod r) fun γ : Γ => ρ γ e) (ω : Γ) (m : ℕ) (hm : ω ^ m = 1)
    (hmr : ¬ r ∣ m) (h : Γ) (hh : h ∉ Subgroup.zpowers ω) :
    ρ h (∑ i ∈ Finset.Ioc 0 m, ρ (ω ^ i) e) ≠ ∑ i ∈ Finset.Ioc 0 m, ρ (ω ^ i) e := by
  classical
  intro heq
  have hmul : ∀ a b : Γ, ρ a (ρ b e) = ρ (a * b) e := fun a b => by
    rw [map_mul]; rfl
  rw [map_sum] at heq
  simp only [hmul] at heq
  set F1 : Γ →₀ ZMod r := ∑ i ∈ Finset.Ioc 0 m, Finsupp.single (h * ω ^ i) 1
  set F2 : Γ →₀ ZMod r := ∑ i ∈ Finset.Ioc 0 m, Finsupp.single (ω ^ i) 1
  have hF : F1 = F2 := by
    apply hind
    simp only [F1, F2, map_sum, Finsupp.linearCombination_single, one_smul]
    exact heq
  have h1 : F1 1 = 0 := by
    simp only [F1, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro hi
    apply hh
    have : h = (ω ^ i)⁻¹ := eq_inv_of_mul_eq_one_left hi
    rw [this]
    exact Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers ω i)
  have h2 : F2 1 = ((m / orderOf ω : ℕ) : ZMod r) := by
    simp only [F2, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [Finset.sum_boole]
    congr 1
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    congr 1
    ext i
    simp [orderOf_dvd_iff_pow_eq_one]
  rw [hF, h2, ZMod.natCast_eq_zero_iff] at h1
  exact hmr (h1.trans (Nat.div_dvd_of_dvd (orderOf_dvd_of_pow_eq_one hm)))

theorem exists_smul_add_stabilizer_le_pigeonhole {Γ A : Type} [Group Γ] [Finite Γ] {r : ℕ} [Fact r.Prime] [AddCommGroup A]
    [Module (ZMod r) A] (ρ : Γ →* (A ≃ₗ[ZMod r] A)) (H : Subgroup Γ) (hcard : Nat.card Γ < r)
    (w b : A) (hw : ∀ h : Γ, h ∉ H → ρ h w ≠ w) :
    ∃ j : ZMod r, ∀ h : Γ, ρ h (j • w + b) = j • w + b → h ∈ H := by
  classical
  by_contra hne
  push Not at hne
  choose φ hφ using hne
  have hinj : Function.Injective φ := by
    intro j j' hjj
    by_contra hne'
    have e1 := (hφ j).1
    have e2 := (hφ j').1
    rw [hjj] at e1
    have : (j - j') • (ρ (φ j') w - w) = 0 := by
      rw [smul_sub, sub_smul, sub_smul, ← map_smul, ← map_smul]
      have := congrArg₂ (· - ·) e1 e2
      simp only [map_add, map_smul, add_sub_add_right_eq_sub] at this
      rw [map_smul, map_smul, this, sub_self]
    rcases smul_eq_zero.1 this with h0 | h0
    · exact hne' (sub_eq_zero.1 h0)
    · exact hw (φ j') (hφ j').2 (sub_eq_zero.1 h0)
  have := Nat.card_le_card_of_injective φ hinj
  rw [Nat.card_zmod] at this
  omega

end G
end PadicSections
