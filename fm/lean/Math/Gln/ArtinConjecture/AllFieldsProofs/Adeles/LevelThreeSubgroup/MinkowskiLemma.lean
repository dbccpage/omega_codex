import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.FiniteDomination.Statements

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.MinkowskiLevelThree

variable {R : Type} [CommRing R] {N : ℕ}

def Level (γ : Matrix (Fin N) (Fin N) R) : Prop :=
  ∃ (j : ℕ) (B : Matrix (Fin N) (Fin N) R),
    γ = 1 + ((3 : R) ^ (j + 1)) • B ∧ ¬ ∀ a b, (3 : R) ∣ B a b

lemma level_ne_one [IsDomain R] (h3 : Prime (3 : R)) {γ : Matrix (Fin N) (Fin N) R}
    (h : Level γ) : γ ≠ 1 := by
  obtain ⟨j, B, rfl, hB⟩ := h
  intro h
  apply hB
  intro a b
  have h0 := congrFun (congrFun (add_eq_left.mp h) a) b
  simp [h3.ne_zero] at h0
  simp [h0]

lemma exists_pow_expand (t : R) (B : Matrix (Fin N) (Fin N) R) (l : ℕ) :
    ∃ C : Matrix (Fin N) (Fin N) R,
      (1 + t • B) ^ l = 1 + ((l : R) * t) • B + (t * t) • C := by
  induction l with
  | zero => exact ⟨0, by simp⟩
  | succ l ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C + t • (C * B) + (l : R) • (B * B), ?_⟩
    rw [pow_succ, hC]
    simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      Nat.cast_succ]
    module

lemma cube_expand (j : ℕ) (B : Matrix (Fin N) (Fin N) R) :
    (1 + ((3 : R) ^ (j + 1)) • B) ^ 3 = 1 + ((3 : R) ^ (j + 1 + 1)) •
      (B + ((3 : R) ^ (j + 1)) • (B * B) + ((3 : R) ^ (2 * j + 1)) • (B * B * B)) := by
  simp only [pow_succ (1 + ((3 : R) ^ (j + 1)) • B), pow_zero, mul_add, add_mul, mul_one,
    one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, mul_assoc]
  module

lemma not_dvd_natCast (h3 : Prime (3 : R)) {l : ℕ} (hl : Nat.Coprime l 3) :
    ¬ (3 : R) ∣ (l : R) := by
  intro hd
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hl
  have h1 : (u : R) * (l : R) + (v : R) * 3 = 1 := by
    have h := congrArg (Int.cast : ℤ → R) huv
    simpa using h
  apply h3.not_dvd_one
  rw [← h1]
  exact dvd_add (hd.mul_left _) (dvd_mul_left _ _)

lemma level_pow_prime (h3 : Prime (3 : R)) {γ : Matrix (Fin N) (Fin N) R} (h : Level γ)
    {p : ℕ} (hp : p.Prime) : Level (γ ^ p) := by
  obtain ⟨j, B, rfl, hB⟩ := h
  by_cases hp3 : p = 3
  · subst hp3
    refine ⟨j + 1, _, cube_expand j B, fun hd => hB fun a b => ?_⟩
    have h := hd a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_assoc] at h
    refine (dvd_add_left ?_).mp h
    exact dvd_add ((dvd_pow_self (3 : R) (Nat.succ_ne_zero j)).mul_right _)
      ((dvd_pow_self (3 : R) (Nat.succ_ne_zero (2 * j))).mul_right _)
  · obtain ⟨C, hC⟩ := exists_pow_expand ((3 : R) ^ (j + 1)) B p
    refine ⟨j, (p : R) • B + ((3 : R) ^ (j + 1)) • C, ?_, fun hd => hB fun a b => ?_⟩
    · rw [hC]
      simp only [smul_add, smul_smul]
      module
    · have h := hd a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
      have h' : (3 : R) ∣ (p : R) * B a b :=
        (dvd_add_left ((dvd_pow_self (3 : R) (Nat.succ_ne_zero j)).mul_right _)).mp h
      exact (h3.dvd_or_dvd h').resolve_left
        (not_dvd_natCast h3 ((Nat.coprime_primes hp Nat.prime_three).mpr hp3))

lemma pow_ne_one [IsDomain R] (h3 : Prime (3 : R)) (m : ℕ) :
    ∀ γ : Matrix (Fin N) (Fin N) R, Level γ → 0 < m → γ ^ m ≠ 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro γ hγ hm
    rcases eq_or_ne m 1 with rfl | h1
    · simpa using level_ne_one h3 hγ
    · obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
      have hk : 0 < k := Nat.pos_of_mul_pos_left hm
      rw [pow_mul]
      exact ih k (lt_mul_left hk hp.one_lt) _ (level_pow_prime h3 hγ hp) hk

lemma level_of_ne_zero
    (hsep : ∀ x : R, (∀ k : ℕ, (3 : R) ^ k ∣ x) → x = 0)
    {A : Matrix (Fin N) (Fin N) R} (hA : A ≠ 0) : Level (1 + (3 : R) • A) := by
  classical
  have hex : ∃ n : ℕ, ¬ ∀ a b, (3 : R) ^ n ∣ A a b := by
    by_contra hc
    push Not at hc
    exact hA (Matrix.ext fun a b => by simpa using hsep _ fun n => hc n a b)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
    refine ⟨Nat.find hex - 1, (Nat.succ_pred_eq_of_pos ?_).symm⟩
    exact (Nat.find_pos hex).mpr fun h => h fun a b => by simp
  have hdiv : ∀ a b, (3 : R) ^ n ∣ A a b :=
    not_not.mp (Nat.find_min hex (by omega : n < Nat.find hex))
  choose B hB using hdiv
  refine ⟨n, Matrix.of B, ?_, fun hd => ?_⟩
  · ext a b
    simp [hB a b, pow_succ]
    ring
  · apply Nat.find_spec hex
    intro a b
    rw [hn, pow_succ, hB a b]
    exact mul_dvd_mul_left _ (hd a b)

end ArtinAllFieldsLemmas.MinkowskiLevelThree

open ArtinAllFieldsLemmas.MinkowskiLevelThree in
theorem ArtinAllFieldsProofs.Dim.minkowskiLevelThreeTorsionFree_holds : ArtinAllFieldsProofs.Dim.MinkowskiLevelThreeTorsionFree := by
  unfold ArtinAllFieldsProofs.Dim.MinkowskiLevelThreeTorsionFree
  intro R _ _ h3 hsep N m A hm h
  by_contra hA
  exact pow_ne_one h3 m _ (level_of_ne_zero hsep hA) hm h
