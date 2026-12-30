import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_dlog_factorization_of_character {H : Type} [Group H] (n : ℕ) (hn : 1 ≤ n) (ψ : H →* ℂˣ)
    (hψ : ∀ z, ψ z ^ n = 1) :
    ∃ (ν : Multiplicative (ZMod n) →* ℂˣ) (χ : H →* Multiplicative (ZMod n)),
      ∀ h, ν (χ h) = ψ h := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  have he := Complex.isPrimitiveRoot_exp n hn0
  set eu : ℂˣ := he.isUnit hn0 |>.unit with heu
  have hu : IsPrimitiveRoot eu n := by
    rw [← IsPrimitiveRoot.coe_units_iff]; simpa [heu] using he
  let E : Multiplicative (ZMod n) ≃* Subgroup.zpowers eu :=
    AddEquiv.toMultiplicative hu.zmodEquivZPowers
  have hmem : ∀ h, ψ h ∈ Subgroup.zpowers eu := by
    intro h; rw [hu.zpowers_eq, mem_rootsOfUnity]; exact hψ h
  let ψ' : H →* Subgroup.zpowers eu := ψ.codRestrict _ hmem
  refine ⟨(Subgroup.zpowers eu).subtype.comp E.toMonoidHom, E.symm.toMonoidHom.comp ψ', ?_⟩
  intro h
  simp [ψ']
