import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.FrobeniusGaloisTwist

noncomputable section

namespace PadicSections
namespace G

open B

theorem fermat_pow_mul_pred_mod_prime {l a : ℕ} (hl : l.Prime) (hcop : Nat.Coprime a l) (t : ℕ) :
    (a ^ (t * (l - 1))) % l = 1 := by
  have h1 : a ^ (l - 1) ≡ 1 [MOD l] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hl] at this
  have h2 : a ^ (t * (l - 1)) ≡ 1 [MOD l] := by
    rw [mul_comm, pow_mul]
    simpa using h1.pow t
  rw [h2]; exact Nat.mod_eq_of_lt hl.one_lt

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem frob_coprime {S : Set (HPlace k L)} {Q : ℕ} {φ : twT k L A l S ≃+* twT k L A l S}
    (hT : twTowHyp k L A l S) (hφ : twFrob Q φ) : Nat.Coprime Q l := by
  have hpos := twFrob_pos hφ
  obtain ⟨d, hd, hQ⟩ := hφ.1
  have hl : l.Prime := hT.2.2.2.2.2.1
  have hlk : (l : k) ≠ 0 := hT.2.2.2.2.2.2.1
  have hp0 : ringChar k ≠ 0 := by
    intro h; rw [hQ, h, zero_pow (by omega)] at hpos; exact lt_irrefl 0 hpos
  have hp : (ringChar k).Prime := by
    rcases CharP.char_is_prime_or_zero k (ringChar k) with h | h
    · exact h
    · exact absurd h hp0
  have hne : ringChar k ≠ l := by
    intro h; apply hlk; rw [← h]; exact ringChar.Nat.cast_ringChar
  rw [hQ]
  exact Nat.Coprime.pow_left _ ((Nat.coprime_primes hp hl).2 hne)

theorem valuationSubring_comap_pow_eq_of_comap_eq {E : Type} [Field E] (φ : E ≃+* E) (W : ValuationSubring E)
    (h : W.comap φ.toRingHom = W) (m : ℕ) : W.comap (φ ^ m).toRingHom = W := by
  induction m with
  | zero => ext a; rfl
  | succ m ih =>
    ext a
    rw [pow_succ]
    show (φ ^ m) (φ a) ∈ W ↔ a ∈ W
    have h1 := SetLike.ext_iff.1 ih (φ a)
    have h2 := SetLike.ext_iff.1 h a
    exact h1.trans h2

theorem exists_towerPlace_enumeration (S : Set (HPlace k L)) (X : Set (HPlace k L)) (hS : S.Finite) :
    ∃ (r : ℕ) (Wc : Fin r → towerPlace k L A l X),
      (∀ i, ∃ V ∈ S, (Wc i).1.comap (algebraMap L _) = V.1) ∧
      (∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1) := by
  haveI := hS.fintype
  let eS : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  choose Wc hWc using fun i : Fin (Fintype.card S) =>
    exists_towerPlace_comap_eq (A := A) (l := l) X (eS i).1
  refine ⟨_, Wc, fun i => ⟨(eS i).1, (eS i).2, hWc i⟩, fun V hV => ⟨eS.symm ⟨V, hV⟩, ?_, ?_⟩⟩
  · show (Wc (eS.symm ⟨V, hV⟩)).1.comap (algebraMap L _) = V.1
    rw [hWc, Equiv.apply_symm_apply]
  · intro j hj
    rw [Equiv.eq_symm_apply]
    apply Subtype.ext; apply Subtype.ext
    exact (hWc j).symm.trans hj

theorem towHyp_insert {S : Set (HPlace k L)} {x : HPlace k L} (hx : x ∉ S)
    (hT : twTowHyp k L A l S) : twTowHyp k L A l (insert x S) :=
  ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1,
    twHypS_insert hx hT.2.2.2.2.2.2.2⟩

theorem comap_algebraMap_eq_of_extends {S S' : Set (HPlace k L)} (W0 : towerPlace k L A l S) (W : towerPlace k L A l S')
    (h : ∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) → (y' ∈ W.1 ↔ y ∈ W0.1)) :
    W.1.comap (algebraMap L _) = W0.1.comap (algebraMap L _) := by
  ext y
  exact h (algebraMap L _ y) (algebraMap L _ y)
    ((intermediateField_coe_algebraMap _ y).trans (intermediateField_coe_algebraMap _ y).symm)

end

end G
end PadicSections

end
