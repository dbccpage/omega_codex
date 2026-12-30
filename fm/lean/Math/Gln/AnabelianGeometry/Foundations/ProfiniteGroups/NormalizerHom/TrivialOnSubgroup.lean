import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.Conjugation
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

namespace PadicSections
namespace G

theorem profinitePow_ofNat {G : Type} [Group G] [TopologicalSpace G] (x : G) (m : ℕ) :
    IsProfinitePow x (ProfiniteInteger.ofNat m) (x ^ m) := by
  intro N _ hN
  exact ⟨m, rfl, by rw [inv_mul_cancel]; exact N.one_mem⟩

theorem exists_mul_pow_mul_inv_pow_toAdd_eq_sum {G' Γ A : Type} [Group G'] [Group Γ] {r : ℕ} [AddCommGroup A]
    [Module (ZMod r) A] (P : Subgroup G') (ρ : Γ →* (A ≃ₗ[ZMod r] A))
    (ka : P →* Multiplicative A) (om : Subgroup.normalizer (P : Set G') →* Γ)
    (hom : ∀ (s : Subgroup.normalizer (P : Set G')) (y : P),
      Multiplicative.toAdd (ka (normalizerConj P s y)) = ρ (om s) (Multiplicative.toAdd (ka y)))
    (t : Subgroup.normalizer (P : Set G')) (y : P) (n : ℕ) :
    ∃ z : P, (z : G') = ((t : G') * y) ^ n * ((t : G')⁻¹) ^ n ∧
      Multiplicative.toAdd (ka z) =
        ∑ i ∈ Finset.Ioc 0 n, ρ (om t ^ i) (Multiplicative.toAdd (ka y)) := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz1, hz2⟩ := ih
    refine ⟨z * normalizerConj P (t ^ (n + 1)) y, ?_, ?_⟩
    · rw [Subgroup.coe_mul, normalizerConj_apply, hz1, SubgroupClass.coe_pow]
      have e1 : ((t : G')⁻¹) ^ n * (t : G') ^ (n + 1) = t := by
        rw [pow_succ, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
      calc ((t : G') * y) ^ n * (t : G')⁻¹ ^ n * ((t : G') ^ (n + 1) * y * ((t : G') ^ (n + 1))⁻¹)
          = ((t : G') * y) ^ n * ((t : G')⁻¹ ^ n * (t : G') ^ (n + 1)) * y *
              ((t : G') ^ (n + 1))⁻¹ := by group
        _ = ((t : G') * y) ^ (n + 1) * (t : G')⁻¹ ^ (n + 1) := by
          rw [e1, ← inv_pow, pow_succ ((t : G') * y)]; group
    · rw [map_mul, toAdd_mul, hz2, hom, map_pow, Finset.sum_Ioc_succ_top (Nat.zero_le n)]

theorem normalizer_hom_eq_one_of_mem {G' Γ A : Type} [Group G'] [Group Γ] {r : ℕ} [Fact r.Prime] [AddCommGroup A]
    [Module (ZMod r) A] (P : Subgroup G') (ρ : Γ →* (A ≃ₗ[ZMod r] A))
    (ka : P →* Multiplicative A) (om : Subgroup.normalizer (P : Set G') →* Γ)
    (hom : ∀ (s : Subgroup.normalizer (P : Set G')) (y : P),
      Multiplicative.toAdd (ka (normalizerConj P s y)) = ρ (om s) (Multiplicative.toAdd (ka y)))
    (y₀ : P) (hind : LinearIndependent (ZMod r) fun γ : Γ => ρ γ (Multiplicative.toAdd (ka y₀)))
    (s : Subgroup.normalizer (P : Set G')) (hs : (s : G') ∈ P) : om s = 1 := by
  apply hind.injective
  have h := hom s y₀
  have e : normalizerConj P s y₀ = ⟨s, hs⟩ * y₀ * (⟨s, hs⟩ : P)⁻¹ := by
    ext; simp [normalizerConj_apply]
  rw [e, map_mul ka, map_mul ka, toAdd_mul, toAdd_mul, map_inv ka, toAdd_inv] at h
  simp only [map_one]
  rw [add_comm, ← add_assoc, neg_add_cancel, zero_add] at h
  exact h.symm

end G
end PadicSections
