import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.MinimalRank.Statement
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.TraceRotation
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.FactorialPowers

noncomputable section

namespace PadicSections
namespace G
namespace IdempotentPowerFamily

open TruncatedWittModel

section gen

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem tw_rep_pow (M : Model W p Sg) (κ : ℕ) (u : List Sg) :
    ∀ n, M.ModelWordOperator κ (List.replicate n u).flatten = M.ModelWordOperator κ u ^ n
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, WordOperatorAppend.tw_append, tw_rep_pow M κ u n, pow_succ]

theorem idem_pow_eq {R : Type} [Monoid R] (P : R) (hP : P * P = P) : ∀ k, 1 ≤ k → P ^ k = P
  | 0, h => by omega
  | 1, _ => pow_one P
  | k + 2, _ => by rw [pow_succ, idem_pow_eq P hP (k + 1) (by omega), hP]

theorem fact_pow_eq {R : Type} [Monoid R] (S : R) (a b : ℕ) (hab : a ≤ b)
    (hP : S ^ a.factorial * S ^ a.factorial = S ^ a.factorial) :
    S ^ b.factorial = S ^ a.factorial := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hab
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk; exact absurd hk (Nat.factorial_ne_zero b)
    · exact h
  rw [hk, pow_mul, idem_pow_eq _ hP k hk1]

theorem s0s_bound (M : Model W p Sg) (hA : M.IsNonemptyWordModel) (hfin : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ))
    (u : List Sg) (hu : u ≠ []) (κ : ℕ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      (WordRotation.RestrictedWordOperator₂ M hA.2.1 κ u) ^ N.factorial * (WordRotation.RestrictedWordOperator₂ M hA.2.1 κ u) ^ N.factorial =
        (WordRotation.RestrictedWordOperator₂ M hA.2.1 κ u) ^ N.factorial ∧
      (LinearMap.range ((WordRotation.RestrictedWordOperator₂ M hA.2.1 κ u) ^ N.factorial)).map (M.L κ).subtype =
        StabOn (M.ModelWordOperator κ u) (M.L κ) :=
  RestrictPowFactorial.idempotent_factorial_powers W p Sg M hA hfin u hu κ (TracePowerCommute.tw_L M hA.2.1 κ u)

theorem rw_pow_coe (M : Model W p Sg) (hA : M.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) (n : ℕ) (x : M.L κ) :
    (((WordRotation.RestrictedWordOperator₂ M hA.2.1 κ u) ^ n) x : M.A κ) = M.ModelWordOperator κ (List.replicate n u).flatten x := by
  rw [tw_rep_pow]
  exact RestrictPowFactorial.restrict_pow_coe _ _ _ n x

end gen

section joint

open KummerReductionSourceData WordOperatorStatements

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem family_mul₂ {Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
    {Sl : Set (LetterTuple X)} {A B : SourceLatticeEndFamily Md} {Av Bv : TargetLatticeEndFamily X Mv}
    (hA : FFm Md Mv Sl A Av) (hB : FFm Md Mv Sl B Bv) :
    FFm Md Mv Sl (fun κ => A κ * B κ) (fun j κ => Av j κ * Bv j κ) := by
  intro κ₀
  obtain ⟨uA, hA0, hA1, hA2⟩ := hA κ₀
  obtain ⟨uB, hB0, hB1, hB2⟩ := hB κ₀
  refine ⟨uB ++ uA, by simp [hB0], ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.1 hd with h | h
    · exact hB1 d h
    · exact hA1 d h
  · intro κ hκ
    refine ⟨fun x => ?_, fun j x => ?_⟩
    · rw [Module.End.mul_apply, (hA2 κ hκ).1, (hB2 κ hκ).1, WordOperatorAppend.tw_append, Module.End.mul_apply]
    · rw [Module.End.mul_apply, (hA2 κ hκ).2, (hB2 κ hκ).2, List.map_append, WordOperatorAppend.tw_append,
        Module.End.mul_apply]

theorem wordFamily_mono {Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
    {Sl Sl' : Set (LetterTuple X)} (hS : Sl ⊆ Sl') {A : SourceLatticeEndFamily Md} {Av : TargetLatticeEndFamily X Mv}
    (hA : FFm Md Mv Sl A Av) : FFm Md Mv Sl' A Av := by
  intro κ₀
  obtain ⟨u, h0, h1, h2⟩ := hA κ₀
  exact ⟨u, h0, fun d hd => hS (h1 d hd), h2⟩

theorem wordFamily_ff1 {Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
    {Sl : Set (LetterTuple X)} {A : SourceLatticeEndFamily Md} {Av : TargetLatticeEndFamily X Mv}
    (hA : FFm Md Mv Sl A Av) : IdempotentCornerMaps.IsWordEndomorphismFamily Md Sl A := by
  intro κ₀
  obtain ⟨u, h0, h1, h2⟩ := hA κ₀
  exact ⟨u, h0, h1, fun κ hκ => (h2 κ hκ).1⟩

theorem stream_family_of_word_family {Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
    {Sl : Set (LetterTuple X)} {A : SourceLatticeEndFamily Md} {Av : TargetLatticeEndFamily X Mv}
    (hA : FFm Md Mv Sl A Av) (j : Fin X.J) : IdempotentCornerMaps.IsWordEndomorphismFamily Mv Set.univ (Av j) := by
  intro κ₀
  obtain ⟨u, h0, _, h2⟩ := hA κ₀
  exact ⟨u.map (prj X j), by simpa using h0, fun _ _ => trivial, fun κ hκ => (h2 κ hκ).2 j⟩

end joint

end IdempotentPowerFamily
end G
end PadicSections
