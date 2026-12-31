import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.Eigenvalues.EigenvalueInSubfield

noncomputable section

namespace PadicSections.G.TranslationOfSum

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Lemmas₅ PadicSections.G.Uniqueness₄ PadicSections.G.TranslationLinearMap

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}

theorem bicharacter_add_left {y₁ y₂ : T.M} (h₁ : y₁ ∈ T.Λ) (h₂ : y₂ ∈ T.Λ) (X : T.M) :
    T.χx (y₁ + y₂) X = T.χx y₁ X * T.χx y₂ X := by
  have h₁₂ : y₁ + y₂ ∈ T.Λ := T.Λ.add_mem h₁ h₂
  have e : (⟨y₁ + y₂, h₁₂⟩ : T.Λ) = ⟨y₁, h₁⟩ + ⟨y₂, h₂⟩ := rfl
  rw [chix_eq_coe_toMul_chi h₁₂, chix_eq_coe_toMul_chi h₁, chix_eq_coe_toMul_chi h₂, e, map_add, AddMonoidHom.add_apply, toMul_add,
    Units.val_mul]

theorem chix_nsmul_left {y : T.M} (hy : y ∈ T.Λ) (n : ℕ) (X : T.M) :
    T.χx (n • y) X = T.χx y X ^ n := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero, chix_eq_coe_toMul_chi T.Λ.zero_mem]
    have e : (⟨0, T.Λ.zero_mem⟩ : T.Λ) = 0 := rfl
    rw [e, map_zero, AddMonoidHom.zero_apply, toMul_zero, Units.val_one]
  | succ n ih =>
    rw [succ_nsmul, bicharacter_add_left (T.Λ.nsmul_mem hy n) hy, ih, pow_succ]

theorem tr_zero (n : ℕ) (A : T.M) : T.Tr n A (0 : T.M → Ω) = 0 := by
  funext X; simp [ThetaVarietyData.Tr]

end

theorem tr_add_sec (hS0c : S0c) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} (hn : 2 ≤ n)
    {P : T.M} (hP : T.IsFixedOverSubfield L P) {A B y : T.M} (hA : n • A ∈ T.Λ) (hB : n • B ∈ T.Λ) (hy : y ∈ T.Λ)
    {f : T.M → Ω} (hf : f ∈ T.Sec L n P) :
    T.Tr n (A + B + y) f =
      (T.cx y ^ n * T.χx y (n • (A + B) + P) * T.χx (n • B) A) • T.Tr n A (T.Tr n B f) := by
  have hS := ((hS0c p K k Ω hp hU h T hT L hL).1 n P P f hn hP hP hf).2.2.2
  funext X
  simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul]
  have e1 : X + (A + B + y) = (X + A + B) + y := by abel
  rw [e1, hS (X + A + B) y hy]
  have e2 : n • (X + A + B) + P = n • X + (n • (A + B) + P) := by rw [smul_add, smul_add, smul_add]; abel
  have e3 : n • (A + B + y) = n • A + n • B + n • y := by rw [smul_add, smul_add]
  rw [e2, chix_add_right, e3, bicharacter_add_left (T.Λ.add_mem hA hB) (T.Λ.nsmul_mem hy n), bicharacter_add_left hA hB,
    chix_nsmul_left hy, chix_add_right (n • B) X A]
  have h1 := chix_ne_zero₂ (T := T) (n • A) X
  have h2 := chix_ne_zero₂ (T := T) (n • B) X
  have h3 := chix_ne_zero₂ (T := T) (n • B) A
  have h4 := chix_ne_zero₂ (T := T) y X
  have h5 : T.χx y (n • X) = T.χx y X ^ n := by
    unfold ThetaVarietyData.χx
    split_ifs
    simp only [ThetaVarietyData.χv, map_nsmul, toMul_nsmul, Units.val_pow_eq_pow_val]
  rw [h5]
  field_simp

theorem tr_add_span (hS0c : S0c) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} (hn : 2 ≤ n)
    {P : T.M} (hP : T.IsFixedOverSubfield L P) {A B y : T.M} (hA : n • A ∈ T.Λ) (hB : n • B ∈ T.Λ) (hy : y ∈ T.Λ)
    {v : T.M → Ω} (hv : v ∈ Submodule.span L (T.Sec L n P)) :
    trL L n (A + B + y) v =
      (T.cx y ^ n * T.χx y (n • (A + B) + P) * T.χx (n • B) A) • trL L n A (trL L n B v) := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact tr_add_sec hS0c hp hU hT hL hn hP hA hB hy hx
  | zero => simp only [map_zero, smul_zero]
  | add x y' _ _ ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]; exact (smul_add _ _ _).symm
  | smul r x _ ih => rw [map_smul, map_smul, map_smul, ih, smul_comm]

end PadicSections.G.TranslationOfSum

end
