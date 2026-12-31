import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaRigidity.FixedFieldDescent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaTower.Compactness

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR IntermediateField

theorem isSigmaNumber_card_of_pow_eq_one {G : Type} [Group G] [Finite G] (Si : Set ℕ) (m : ℕ) (hm : IsSigmaNumber Si m)
    (hpow : ∀ g : G, g ^ m = 1) : IsSigmaNumber Si (Nat.card G) := by
  intro q hq hqd
  have := Fact.mk hq
  let _ := Fintype.ofFinite G
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) q (by rwa [← Nat.card_eq_fintype_card])
  exact hm q hq (hx ▸ orderOf_dvd_of_pow_eq_one (hpow x))

theorem pow_finrank_apply_eq_of_isGalois {K A : Type} [Field K] [Field A] [Algebra K A] (E : IntermediateField K A)
    [FiniteDimensional K E] [IsGalois K E] (u : A ≃ₐ[K] A) :
    ∀ x ∈ E, (u ^ Module.finrank K E) x = x := by
  intro x hx
  have h1 : (AlgEquiv.restrictNormalHom (F := K) (K₁ := A) E u) ^ Module.finrank K E = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]; exact pow_card_eq_one'
  rw [← map_pow] at h1
  have h2 := AlgEquiv.restrictNormal_commutes (u ^ Module.finrank K E) E ⟨x, hx⟩
  have h3 : (u ^ Module.finrank K E).restrictNormal E = 1 := h1
  rw [h3] at h2
  exact h2.symm

theorem le_fixedField_zpowers {K A : Type} [Field K] [Field A] [Algebra K A] (v : A ≃ₐ[K] A)
    (P : IntermediateField K A) (h : ∀ x ∈ P, v x = x) :
    P ≤ IntermediateField.fixedField (Subgroup.zpowers v) := by
  intro x hx
  rw [IntermediateField.mem_fixedField_iff]
  intro f hf
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
  have h2 : ∀ m : ℕ, (v ^ m) x = x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, h x hx, ih]
  rcases Int.eq_nat_or_neg m with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact h2 m
  · rw [zpow_neg, zpow_natCast]
    conv_lhs => rw [← h2 m]
    exact AlgEquiv.symm_apply_apply _ _

theorem apply_eq_of_mem_normalClosure {K A : Type} [Field K] [Field A] [Algebra K A] [Normal K A]
    (v : A ≃ₐ[K] A) (E : IntermediateField K A) (h : ∀ τ : A ≃ₐ[K] A, ∀ x ∈ E, v (τ x) = τ x) :
    ∀ x ∈ normalClosure K E A, v x = x := by
  have hle : normalClosure K E A ≤ IntermediateField.fixedField (Subgroup.zpowers v) := by
    rw [normalClosure_def'']
    refine iSup_le fun τ => le_fixedField_zpowers v _ fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).1 hy
    exact h τ x hx
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) v (Subgroup.mem_zpowers v)

theorem isSeparable_normalClosure₂ {K A : Type} [Field K] [Field A] [Algebra K A] [Normal K A]
    (E : IntermediateField K A) [Algebra.IsSeparable K E] :
    Algebra.IsSeparable K (normalClosure K E A) := by
  have hE : E ≤ separableClosure K A := (le_separableClosure_iff K A E).2 inferInstance
  refine (le_separableClosure_iff K A _).1 ?_
  rw [normalClosure_def'']
  refine iSup_le fun τ y hy => ?_
  obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).1 hy
  rw [mem_separableClosure_iff]
  have := (mem_separableClosure_iff).1 (hE hx)
  exact (AlgEquiv.isSeparable_iff (e := τ)).2 this

end ProSigmaTower
end G
end PadicSections
