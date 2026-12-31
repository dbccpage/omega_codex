import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.InertiaLemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompatibleExponents.PrimePowerMinusOne

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE

theorem valuation_eq_one_of_pow_pow_eq_self {L : Type} [Field L] (w : ValuationSubring L) {p m : ℕ} (hp : p.Prime)
    {x : L} (hx : x ^ (p ^ m) = x) (hm : 1 ≤ m) (hx0 : x ≠ 0) : w.valuation x = 1 := by
  have h1 : x ^ (p ^ m - 1) = 1 := by
    have h2 : x ^ (p ^ m - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), hx, one_mul]
    exact mul_right_cancel₀ hx0 h2
  have h3 : (w.valuation x) ^ (p ^ m - 1) = 1 := by rw [← map_pow, h1, map_one]
  have h4 : p ^ m - 1 ≠ 0 := by
    have : 2 ≤ p ^ m := le_trans hp.two_le (Nat.le_self_pow (by omega) _)
    omega
  exact (pow_eq_one_iff_left h4).1 h3

theorem sub_one_mem_kSet {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP (Cl K) p] {x : Cl K}
    (hx : x ∈ kSet (K := K) p) : x - 1 ∈ kSet (K := K) p := by
  obtain ⟨m, hm, hxm⟩ := hx
  exact ⟨m, hm, by rw [sub_pow_char_pow, hxm, one_pow]⟩

theorem characterPullback_forall_mem_kz {p : ℕ} {F : Type} [Field F] (c : F) : ∀ x ∈ kz (F := F) p, x ∈ MaximalSolvablePrimeToPExtension₂ p c := by
  intro x hx
  let E : IntermediateField (kz (F := F) p) (Cl (RatFunc F)) := ⊥
  have h5 : ∀ w : ValuationSubring (Cl (RatFunc F)), w ≠ ⊤ → OffFour c w →
      ∀ h : GK (RatFunc F), (∀ x ∈ kz (F := F) p, h x = x) → InertAt h w → ∀ x ∈ E, h x = x := by
    intro w _ _ h hh _ y hy
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hy
    exact hh r.1 r.2
  have h4 : Nat.Coprime (Module.finrank (kz (F := F) p) E) p := by
    rw [IntermediateField.finrank_bot]; exact Nat.coprime_one_left p
  haveI : Subsingleton (E ≃ₐ[kz (F := F) p] E) := ⟨fun f g => AlgEquiv.ext fun x => by
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 x.2
    have : x = algebraMap _ E r := Subtype.ext hr.symm
    rw [this, f.commutes, g.commutes]⟩
  have key : E.restrictScalars (RatFunc F) ≤ MaximalSolvablePrimeToPExtension₂ p c := by
    unfold MaximalSolvablePrimeToPExtension₂
    exact le_iSup_of_le ⟨E, inferInstance, inferInstance, inferInstance, h4, h5⟩ le_rfl
  apply key
  show x ∈ E
  exact IntermediateField.mem_bot.2 ⟨⟨x, hx⟩, rfl⟩

theorem characterPullback_forall_mem_kSet {p : ℕ} {F : Type} [Field F] (c : F) : ∀ x ∈ kSet (K := RatFunc F) p, x ∈ MaximalSolvablePrimeToPExtension₂ p c :=
  fun x hx => characterPullback_forall_mem_kz c x (IntermediateField.subset_adjoin _ _ hx)

end LFunctionModPrime
end G
end PadicSections
