import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def MultiplicationByPFirstClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (L : IntermediateField K Ω) (X : T.M), IsAlgClosedFiniteTrdeg L → T.fl (p • X) ≤ L → T.fl X ≤ L

def MultiplicationClauseForFactor (P : ℕ → ℕ → Prop) : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (L : IntermediateField K Ω) (n : ℕ) (A : T.M) (f : T.M → Ω) (m : ℕ), IsAlgClosedFiniteTrdeg L → 2 ≤ n → T.IsFixedOverSubfield L A →
    f ∈ T.Sec L n A → P p m → (fun X => f (m • X)) ∈ T.Sec L (m ^ 2 * n) (m • A)

abbrev MultiplicationClauseCoprime : Prop := MultiplicationClauseForFactor fun p m => 1 ≤ m ∧ ¬ p ∣ m

abbrev MultiplicationClausePrime : Prop := MultiplicationClauseForFactor fun p m => m = p

end PadicSections.G.Mv

namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem fixedPoint_nsmul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)
    (L : IntermediateField K Ω) (A : T.M) (m : ℕ) (hA : T.IsFixedOverSubfield L A) : T.IsFixedOverSubfield L (m • A) := by
  intro σ hσ
  rw [smul_comm, hA σ hσ]

theorem pp_of_multiplication_clauses (h1 : MultiplicationByPFirstClause) (hc : MultiplicationClauseCoprime) (hp : MultiplicationClausePrime) : MultiplicationByIntegerProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hpr hU h T hT
  refine ⟨fun L X hL hX => h1 p K k Ω hpr hU h T hT L X hL hX, ?_⟩
  intro L n A f m hL hn hA hf hm
  induction m using Nat.strong_induction_on generalizing n A f with
  | _ m ih =>
    by_cases hpm : p ∣ m
    · obtain ⟨m', rfl⟩ := hpm
      have hm' : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with h0 | h0
        · subst h0; simp at hm
        · exact h0
      have hlt : m' < p * m' := by
        have := hpr.two_le
        nlinarith
      have hg := ih m' hlt n A f hn hA hf hm'
      have hn' : 2 ≤ m' ^ 2 * n := by
        have : 1 ≤ m' ^ 2 := Nat.one_le_pow _ _ hm'
        nlinarith
      have := hp p K k Ω hpr hU h T hT L (m' ^ 2 * n) (m' • A) (fun X => f (m' • X)) p hL hn'
        (fixedPoint_nsmul T L A m' hA) hg rfl
      have e1 : (p * m') ^ 2 * n = p ^ 2 * (m' ^ 2 * n) := by ring
      have e2 : (p * m') • A = p • (m' • A) := by rw [smul_smul, mul_comm]
      have e3 : (fun X => f ((p * m') • X)) = fun X => f (m' • (p • X)) := by
        funext X; rw [smul_smul, mul_comm]
      rw [e1, e2, e3]
      exact this
    · exact hc p K k Ω hpr hU h T hT L n A f m hL hn hA hf ⟨hm, hpm⟩

end PadicSections.G.Mv
