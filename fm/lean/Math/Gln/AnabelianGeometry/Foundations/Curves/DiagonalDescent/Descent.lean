import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalDescent.Statement
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem diagonal_difference_mem_and_ne_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (C : Cv K Ω)
    (hC : C.IsCurveModel) (S : Sf T C C) (hG2 : G2 C C (k0 K k Ω) S.P₁ S.P₂) (s₁ : Sp Ω)
    (h₁ : PlaceSpecializesTo C (k0 K k Ω) s₁ S.P₁ S.P₂) (h₂ : PlaceSpecializesTo C (k0 K k Ω) s₁ S.P₂ S.P₂) :
    S.δ S.Δ₁.t₀ ∈ s₁.w ∧ S.δ S.Δ₁.t₀ ≠ 0 := by
  have hF : ∀ L : IntermediateField K Ω, S.Δ₁.t₀ ∈ C.FunctionSubfieldOver L :=
    fun L => Subfield.subset_closure (Or.inl S.Δ₁.h₀)
  have hP₂ : S.Δ₁.t₀ ∈ S.P₂.1 :=
    ((genericValuesStatement_holds p K k Ω hp hU C hC (k0 K k Ω)).2 S.P₂).1.1 hG2.1 _ (hF _)
  refine ⟨sub_mem (h₁ _ (hF _) hP₂).1 (h₂ _ (hF _) hP₂).1, ?_⟩
  set L := C.ptF (k0 K k Ω) S.P₂
  have hGv := (genericValuesStatement_holds p K k Ω hp hU C hC L).2 S.P₁
  have hP₁ : S.Δ₁.t₀ ∈ S.P₁.1 := hGv.1.1 hG2.2 _ (hF _)
  have hnc : S.Δ₁.t₀ ∉ Set.range (algebraMap Ω C.F) := by
    rintro ⟨c, hc⟩
    have h := S.Δ₁.h₁
    rw [← hc, Derivation.map_algebraMap] at h
    exact zero_ne_one h
  have hTr := (hGv.2.2.2 _ (hF _) hP₁ hnc).1.1 hG2.2
  have hmem : C.vl S.P₂ S.Δ₁.t₀ ∈ L :=
    IntermediateField.subset_adjoin K _ (Or.inr ⟨S.Δ₁.t₀, hF _, hP₂, rfl⟩)
  intro h0
  have he : C.vl S.P₁ S.Δ₁.t₀ = C.vl S.P₂ S.Δ₁.t₀ := sub_eq_zero.1 h0
  apply hTr
  rw [he]
  exact isAlgebraic_algebraMap (⟨_, hmem⟩ : L)

theorem descentFromDiagonalOrder_of_parts (hA : CartierDiagonalOrder) (hB : NoPoleAtDiagonal) : DescentFromDiagonalOrder := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hOn hFd x x₀ s₀ s₁ N hx₀ hPn hiff hDv hMd1 n₀ hn φ hφ
  have hAt := hDv.2
  obtain ⟨hδw, hδ0⟩ := diagonal_difference_mem_and_ne_zero hp hU C hC.1 S hS.2.2.2.2.2.1 s₁ hAt.2.1 hAt.2.2.1
  have hAx := hA p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hOn hFd x x₀ s₀ s₁ hx₀ hPn hiff hDv
  have hBx := hB p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hOn hFd x x₀ s₀ s₁ hx₀ hPn hiff hDv
  let P : ℕ → Prop := fun n => ∀ ψ ∈ S.om (k0 K k Ω) x, ψ / S.δ S.Δ₁.t₀ ^ n ∈ s₁.w →
    S.MemLocalizedSubmodule (k0 K k Ω) x s₀ N ψ
  have base : ∀ n, n₀ ≤ n → P n := fun n hn' ψ hψ hw =>
    hn ψ hψ (div_pow_mem_of_le s₁.w hδw hδ0 hn' hw)
  have step : ∀ n, P (p * (n + 1) - 1) → P n := by
    intro n hP ψ hψ hw
    obtain ⟨b, hb, hb1, χ, hχ, hC1, hord⟩ := hAx ψ hψ
    obtain ⟨b₂, hb₂, hb₂1, hb₂N⟩ := hP χ hχ (hord n hw)
    refine ⟨b₂ * b, mul_mem_bx S _ x hb₂ hb, specialization_mul_one s₀ hb₂1 hb1, ?_⟩
    have hpow : b₂ ^ p * χ ∈ N := by
      have e : b₂ ^ p * χ = b₂ ^ (p - 1) * (b₂ * χ) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.one_le]
      rw [e]
      exact hMd1.2.2.1 _ (pow_mem_bx S _ x hb₂ _) _ hb₂N
    have h3 := hMd1.2.2.2 _ hpow _ (c1_smul S p _ x hC1 hb₂.1)
    rw [mul_assoc]
    exact h3
  have all : ∀ d n, n₀ - n ≤ d → P n := by
    intro d
    induction d with
    | zero => intro n hn'; exact base n (by omega)
    | succ d ih =>
      intro n hn'
      by_cases hle : n₀ ≤ n
      · exact base n hle
      · apply step
        apply ih
        have : 2 * (n + 1) ≤ p * (n + 1) := Nat.mul_le_mul_right _ hp.two_le
        omega
  exact all n₀ 0 (by omega) φ hφ (by rw [pow_zero, div_one]; exact hBx φ hφ)

end PadicSections.G.Mv
