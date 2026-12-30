import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Monotone

noncomputable section

namespace PadicSections
namespace G
namespace HE

theorem coprime_prime_pow_sub_one {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) : Nat.Coprime p (p ^ n - 1) := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  have h1 : p ∣ p ^ n := dvd_pow_self p (by omega)
  have h2 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
  have := Nat.dvd_sub h1 h
  rw [show p ^ n - (p ^ n - 1) = 1 by omega] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem exists_pow_pow_eq_self_of_rootOfUnity {F : Type} [Field F] {p k : ℕ} (hk : 1 ≤ k) (hkp : Nat.Coprime p k) {w : F}
    (hw : w ^ k = 1) : ∃ N, 1 ≤ N ∧ w ^ (p ^ N) = w := by
  refine ⟨Nat.totient k, Nat.totient_pos.mpr (by omega), ?_⟩
  have hmod : p ^ Nat.totient k ≡ 1 [MOD k] := Nat.ModEq.pow_totient hkp
  rw [pow_eq_pow_mod _ hw, hmod, ← pow_eq_pow_mod _ hw, pow_one]

theorem finite_eqLocusField_iterateFrobenius {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] {L : ℕ} (hL : 1 ≤ L) :
    (((iterateFrobenius F p L).eqLocusField (RingHom.id F) : Subfield F) : Set F).Finite := by
  have h1 : 1 < p ^ L := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  refine (Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero F h1)).subset ?_
  intro x hx
  have : iterateFrobenius F p L x = x := hx
  rw [iterateFrobenius_def] at this
  simp [this]

variable {K : Type} [Field K] {p : ℕ} {D : Datum K}

theorem map_zero_of_isEquivariantConstantEmbedding {io : D.Om → Cl K} (hio : IsEquivariantConstantEmbedding p D io) (hp : p.Prime) : io 0 = 0 := by
  have h0 : (0 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  have := (hio.2.2.2.1 0 h0 0 h0).1
  rw [add_zero] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

theorem constEmbedding_ne_zero {io : D.Om → Cl K} (hio : IsEquivariantConstantEmbedding p D io) (hp : p.Prime) {c : D.Om}
    (hc : c ∈ algebraicConstants p D) (h0 : c ≠ 0) : io c ≠ 0 := by
  intro h
  have h0' : (0 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  exact h0 (hio.1 hc h0' (h.trans (map_zero_of_isEquivariantConstantEmbedding hio hp).symm))

end HE
end G
end PadicSections
