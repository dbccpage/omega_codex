import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.Main
noncomputable section
open scoped Classical TensorProduct Pointwise
open Matrix NumberField Function
namespace ArtinAllFields.Cx
open Ch
variable {N : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R]

def contributionIdeal (S : Set (Pl K)) (δ : Fin N → (Af K)ˣ →* Rˣ) (I : Pos K) : Ideal R :=
  .span {r | ∃ u : Kˣ, IsSUnit S (princ u) ∧ r = ∏ i, (δ i (part {v ∈ S | i.1 ∈ I v} (princ u)) : R) - 1}

variable (N) in
def IsFamily (I : Pos K) : Prop := ∃ k, 0 < k ∧ k < N ∧ ∀ v, I v ⊆ .range N ∧ (I v).card = k

theorem strata (N s D : ℕ) : ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K R W : Type) [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
    [AddCommGroup W] [Module R W] (X : Side p K) (S : Set (Pl K)) (δ : Fin N → (Af K)ˣ →* Rˣ), IsChar p S δ → S.ncard ≤ s → deg K ≤ D →
    ∀ A₀ A, X.IsSupp S A₀ → X.IsSupp S A → ∀ r : R, (∀ I ∈ A \ A₀, IsFamily N I → r ∈ contributionIdeal S δ I) →
      Htpy R 0 (fun x : (X.rel (X.ps W S δ) A₀ A).Ch => r ^ e • x) 0 := by
  refine ⟨2 ^ (N + 1) * 2 ^ (s * N), fun p _ K R W _ _ _ _ _ _ X S δ h le _ A₀ A h₀ hA r hr => FlagStrata.htpy_of_mem X.valid_rel (FlagStrata.to_rel h ?_)⟩
  have := h.lev.finite.fintype
  rw [pow_mul r]
  refine Ideal.pow_mem_of_pow_mem _ (FlagStrata.main h h₀ .univ hA fun I m => ⟨Finset.mem_univ _, hr I m.1 ?_⟩) ?_
  · obtain ⟨F, a, b, t, rfl⟩ := m.2
    exact ⟨Module.finrank K F, Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 b), by simpa using Submodule.finrank_lt t,
      fun v => ⟨EndAndLeviPositions.pos_subset X F a v, EndAndLeviPositions.card_pos X F a v⟩⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right N le)

theorem central {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] {W : Type} [AddCommGroup W] [Module R W] (X : Side p K) {S} {δ : Fin N → (Af K)ˣ →* Rˣ}
    (h : IsChar p S δ) (A) {r} (hr : r ∈ contributionIdeal S δ fun _ => .range N) : Htpy R 0 (fun x : (X.ord S δ A W).Ch => r • x) 0 :=
  FlagStrata.htpy_of_mem X.valid_sys (FlagStrata.centre h hr)

end ArtinAllFields.Cx
