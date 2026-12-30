import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.QuasiPeriodicity
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.LatticePointOperator

noncomputable section

open Classical

namespace PadicSections.G.WeilPairingNondegenerate₂

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem sq_smul' {M : Type} [AddCommGroup M] (m : ℕ) (B : M) : (m ^ 2) • B = m • (m • B) := by
  rw [pow_two, mul_nsmul']

theorem weilPairing_nondegenerate₂ {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (h0c : S0c) (hDv : Dv) (hDs : ThetaFunctionThirdStatement) {n : ℕ} (hn : ¬ p ∣ n) {A : T.M} (hA : n • A ∈ T.Λ)
    (hAB : ∀ B, n • B ∈ T.Λ → T.ee n A B = 1) : A ∈ T.Λ := by
  rcases Nat.lt_or_ge n 2 with hlt | h2
  · interval_cases n
    · exact absurd (dvd_zero p) hn
    · simpa using hA
  obtain ⟨L, hL, hFA⟩ := hT.o5h A
  have hF0 : T.IsFixedOverSubfield L (0 : T.M) := fun σ _ => smul_zero σ
  have hFnA : T.IsFixedOverSubfield L (n • A) := fun σ hσ => by rw [smul_comm, hFA σ hσ]
  have hFmA : T.IsFixedOverSubfield L (-(n • A)) := fun σ hσ => by rw [smul_neg, hFnA σ hσ]
  have h22 : 2 ≤ n ^ 2 := le_trans h2 (Nat.le_self_pow two_ne_zero n)
  have hS := (h0c p K k Ω hp hU h T hT L hL).2 n A h2 hn hFA
  have hS1 := ((h0c p K k Ω hp hU h T hT L hL).1 (n ^ 2) (n • A) 0 _ h22 hFnA hF0 hS).2.1
    (-(n • A)) (T.Λ.neg_mem hA) hFmA
  have e0 : n • A + -(n • A) = n • (0 : T.M) := by simp
  rw [e0] at hS1
  have hy0 : ∀ y ∈ T.Λ, T.χx y 0 = 1 := fun y hy => by simp [ThetaVarietyData.χx, hy, ThetaVarietyData.χv]
  obtain ⟨a, -, hf⟩ := hDs p K k Ω hp hU h T hT L hL n 0 _ h2 hn hF0 hS1 (by
    intro B hB _
    have hB' : n • B ∈ T.Λ := hB
    funext X
    simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul]
    have e1 : n • (X + B) + A = (n • X + A) + n • B := by rw [smul_add]; abel
    rw [e1, theta_add hT hB', chi_add_right T (T.Λ.neg_mem hA), sq_smul', chi_swap T hB' n X,
      chi_add_right T hB', hy0 _ hB', chi_neg_left T hA]
    have hab := hAB B hB'
    simp only [ThetaVarietyData.ee] at hab
    rw [div_eq_one_iff_eq (chi_ne_zero T _ _)] at hab
    rw [← hab, chi_neg_left T hA B]
    have h1 := chi_ne_zero T (n • A) B
    have h3 := chi_ne_zero T (n • B) (n • X)
    field_simp)
  simp only [add_zero] at hf
  have ha0 : a ≠ 0 := by
    intro ha0
    obtain ⟨X0, hX0⟩ := hT.o6c L hL
    have hne := (hT.o6d L hL X0 hX0).1
    obtain ⟨Y, hY⟩ := (hDv p K k Ω hp hU h T hT n hn).1 (X0 - A)
    have e : X0 = (n • Y + A) + -(n • Y - (X0 - A)) := by abel
    rw [e, theta_add hT (T.Λ.neg_mem hY)] at hne
    have h5 := hf Y
    rw [ha0, zero_mul] at h5
    have h6 : T.ϑ (n • Y + A) = 0 := (mul_eq_zero.mp h5).resolve_left (chi_ne_zero T _ _)
    rw [h6, mul_zero] at hne
    exact hne rfl
  have key : ∀ Y, T.ϑ (n • Y + A) = 0 ↔ T.ϑ (n • Y) = 0 := by
    intro Y
    have h5 := hf Y
    constructor
    · intro h6
      rw [h6, mul_zero] at h5
      exact (mul_eq_zero.mp h5.symm).resolve_left ha0
    · intro h6
      rw [h6, mul_zero] at h5
      exact (mul_eq_zero.mp h5).resolve_left (chi_ne_zero T _ _)
  apply hT.o9
  intro X
  obtain ⟨Y, hY⟩ := (hDv p K k Ω hp hU h T hT n hn).1 X
  have hl := T.Λ.neg_mem hY
  have h1 : T.ϑ (X + A) = T.cx (-(n • Y - X)) * T.χx (-(n • Y - X)) (n • Y + A) *
      T.ϑ (n • Y + A) := by
    rw [← theta_add hT hl]; congr 1; abel
  have h2' : T.ϑ X = T.cx (-(n • Y - X)) * T.χx (-(n • Y - X)) (n • Y) * T.ϑ (n • Y) := by
    rw [← theta_add hT hl]; congr 1; abel
  rw [h1, h2', mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero, key Y]
  simp only [PadicSections.G.ThetaTranslationOperators.c_ne_zero, chi_ne_zero, false_or]

end PadicSections.G.WeilPairingNondegenerate₂
