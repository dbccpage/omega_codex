import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BlowupFlag
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.ExchangeEntries
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B.T
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical
open LocusNewCoordinate
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {k : ℕ} {R R' : Type} [CommRing R] [CommRing R']

def turnLoc {n : ℕ} (ζ : R) (P : Loc D.K n R) : Loc D.K n R :=
  ⟨P.toPar.swap D, P.t, fun v g => unipotentConj P.t (turnMat D ζ P.t v) (P.c v g)⟩

theorem turnLoc_toLoc {n : ℕ} (ζ : R) (P : Sol D.K n R) : (P.turn D ζ).toLoc = turnLoc ζ P.toLoc := rfl

theorem turnMat_map {n : ℕ} (f : R →+* R') (ζ : R) (t : Fin n → R) (v) : (turnMat D ζ t v).map f = turnMat D (f ζ) (f ∘ t) v := by
  ext i k
  simp only [turnMat, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> simp_all <;> (split_ifs <;> simp [map_prod])

theorem turnLoc_map {n : ℕ} (f : R →+* R') (ζ : R) (P : Loc D.K n R) : (turnLoc ζ P).map f = turnLoc (f ζ) (P.map f) := by
  refine Loc.ext rfl ?_ rfl ?_
  · funext v g i; simp only [turnLoc, Par.swap, Par.map_δ, Loc.map_toPar]
  · funext v g; simp only [turnLoc, Loc.map_c, Loc.map_t]
    rw [map_uconj P.t f, turnMat_map]; rfl


theorem exchange_eq_shift_half (i : Fin (k + k + 1 + 1)) : exchangeIntervalsFin 0 k i = sh ((k + k + 1) / 2 + 1) i := by
  have hk : (k + k + 1) / 2 = k := by omega
  have hi := i.2
  apply Fin.ext
  simp only [exchangeIntervalsFin, sh, Fin.val_ofNat, exchangeIntervals, hk]
  split_ifs with h1 h2
  · rw [show (i : ℕ) + k + 1 = k + 1 + i by omega]
  · rw [Nat.mod_eq_of_lt (by omega : (i : ℕ) - k - 1 < k + k + 1 + 1),
      show k + 1 + (i : ℕ) = ((i : ℕ) - k - 1) + (k + k + 1 + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · omega

theorem xMat_eq {R : Type} [CommRing R] (ζ : R) (t : Fin (k + k + 1) → R) (v : WildPrime D.K) :
    xMat 0 k (DistinguishedWildPrimes D) ζ t v = turnMat D ζ t v := by
  have hN : (Matrix.of fun i j : Fin (k + k + 1 + 1) => if 0 ≤ j.1 ∧ j.1 ≤ 0 + k ∧ i.1 = j.1 + k + 1 then
        ζ * ∏ l : Fin (k + k + 1) with (0 ≤ l.1 ∧ l.1 ≤ 0 + 2 * k) ∧ ¬ (j.1 ≤ l.1 ∧ l.1 < i.1), t l else 0 : Mat (k + k + 1) R) =
      Matrix.of fun i j => if i.1 = (k + k + 1) / 2 + 1 + j.1 then ζ * ∏ l : Fin (k + k + 1) with ¬ (j.1 ≤ l.1 ∧ l.1 < i.1), t l else 0 := by
    ext i j
    simp only [Matrix.of_apply]
    have hi := i.2
    by_cases hc : i.1 = k + 1 + j.1
    · rw [if_pos (by omega), if_pos (by omega)]
      congr 1
      exact Finset.prod_congr (Finset.filter_congr fun l _ => by have := l.2; omega) fun _ _ => rfl
    · rw [if_neg (by omega), if_neg (by omega)]
  dsimp only [xMat, turnMat]
  rw [hN]

theorem turnMat_mem (ζ : R) (t : Fin (k + k + 1) → R) {v : WildPrime D.K} (hv : v ∈ DistinguishedWildPrimes D) :
    turnMat D ζ t v = 1 + xN 0 k (up v.1) ζ t := by rw [← xMat_eq, xMat_mem ζ t hv]
theorem turnMat_not (ζ : R) (t : Fin (k + k + 1) → R) {v : WildPrime D.K} (hv : v ∉ DistinguishedWildPrimes D) : turnMat D ζ t v = 1 := by
  rw [← xMat_eq, xMat_not ζ t hv]

theorem swap_δ (P : Par D.K (k + k + 1) R) (v : WildPrime D.K) (g : Dec v.1) (i : Fin (k + k + 1 + 1)) :
    (P.swap D).δ v g i = P.δ v g (if v ∈ DistinguishedWildPrimes D then exchangeIntervalsFin 0 k i else i) := by
  simp only [Par.swap, exchange_eq_shift_half]

theorem turnLoc_neg (ζ : R) (P : Loc D.K (k + k + 1) R) : turnLoc (-ζ) (turnLoc ζ P) = P := by
  have hk : 0 + 2 * k + 1 ≤ k + k + 1 := by omega
  refine Loc.ext rfl ?_ rfl ?_
  · funext v g i
    show ((P.toPar.swap D).swap D).δ v g i = P.δ v g i
    rw [swap_δ, swap_δ]
    split_ifs with h
    · rw [exchange_exchange_eq_self hk]
    · rfl
  · funext v g
    show unipotentConj P.t (turnMat D (-ζ) P.t v) (unipotentConj P.t (turnMat D ζ P.t v) (P.c v g)) = P.c v g
    by_cases hv : v ∈ DistinguishedWildPrimes D
    · obtain ⟨h1, -, h3⟩ := (isUni_xN hk (up v.1) ζ P.t).uinv P.t
      have h1' := (h1.uinv P.t).2.1
      rw [turnMat_mem _ _ hv, turnMat_mem _ _ hv, xN_neg, ← unipotentInv_one_add_exchangeNilpotent hk]
      have e : uinv P.t (uinv P.t (1 + xN 0 k (up v.1) ζ P.t)) = 1 + xN 0 k (up v.1) ζ P.t := by
        have h4 : groupLaw₂ P.t (groupLaw₂ P.t ⟨uinv P.t (uinv P.t (1 + xN 0 k (up v.1) ζ P.t)), 0⟩
            ⟨uinv P.t (1 + xN 0 k (up v.1) ζ P.t), 0⟩) ⟨1 + xN 0 k (up v.1) ζ P.t, 0⟩ =
            (⟨1 + xN 0 k (up v.1) ζ P.t, 0⟩ : El (k + k + 1) R) := by
          rw [h1', one_groupMul]
        rw [groupMul_assoc, ((isUni_xN hk (up v.1) ζ P.t).uinv P.t).2.1, groupMul_one] at h4
        exact congrArg El.y h4
      rw [unipotentConj, e, unipotentConj]
      simp only [← groupMul_assoc, h3, one_groupMul]
      rw [groupMul_assoc, h3, groupMul_one]
    · rw [turnMat_not _ _ hv, turnMat_not _ _ hv, ArtinAllFieldsProofs.TwoFlagLocus.B.uconj_one, ArtinAllFieldsProofs.TwoFlagLocus.B.uconj_one]

end ArtinAllFieldsProofs.TwoFlagLocus.B.T
