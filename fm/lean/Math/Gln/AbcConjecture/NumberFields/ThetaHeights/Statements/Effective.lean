module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Statements.FaltingsHeight

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open NumberField Height Module

def TopThetaWith (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      finrank ℚ L = d → ProportionalTo i (thetaConstant M τ) y →
        2 * logHeight y ≤ (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C g n M d

def TopThetaEff : Prop :=
  ∃ (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ),
    Computable₂ M₀ ∧ Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      TopThetaWith M₀ C

def TopFaltingsWith (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ g n ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      finrank ℚ L = d → ProportionalTo i (thetaConstant M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) → ThetaRelationsDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular →
          m.relFaltingsHeight ≤
            (((g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C g n M d : ℝ) : EReal)

def TopFaltingsEff : Prop :=
  ∃ (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ),
    Computable₂ M₀ ∧ Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      TopFaltingsWith M₀ C

def FrameGainWith (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M →
    FrameGain g M ((frameDegree g : ℝ) - 1 / (n + 1 : ℝ)) (fun d => (C g n M d : ℝ))

def SectionBoundWith (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M → ∀ n : ℕ,
    SectionBound g M (1 / (n + 1 : ℝ)) (fun d => (C g n M d : ℝ))

theorem topTheta_of_with {M₀ : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ → ℕ} (h : TopThetaWith M₀ C) :
    TopTheta := by
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨hpos, h'⟩ := h g n
  refine ⟨M₀ g n, hpos, fun M hM hdvd d => ⟨C g n M d, fun τ hτ L _ _ i y hd hy => ?_⟩⟩
  have key := h' M hM hdvd d τ hτ L i y hd hy
  have hD : 0 ≤ Real.log |(discr L : ℝ)| := log_abs_discr_nonneg L
  have : (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| ≤ (g + ε) * Real.log |(discr L : ℝ)| :=
    mul_le_mul_of_nonneg_right (by linarith) hD
  linarith

theorem topTheta_of_eff (h : TopThetaEff) : TopTheta := by
  obtain ⟨M₀, C, -, -, hC⟩ := h
  exact topTheta_of_with hC

end AbcNumberFields.ThetaHeights
