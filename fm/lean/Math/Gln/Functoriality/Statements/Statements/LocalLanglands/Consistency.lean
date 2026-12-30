import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
open NumberField MeasureTheory Matrix LocalCorrespondence.LF
noncomputable section
namespace LocalCorrespondence
def Fields : Prop :=
  (∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K],
    ∃ (x : LF) (c : x.K ≃+* K), Continuous c ∧ Continuous c.symm) ∧
  ∀ x : LF, CharZero x.K ∧ ∃ _ : ValuativeRel x.K, IsNonarchimedeanLocalField x.K ∧ ∀ a b : x.K, a ≤ᵥ b ↔ ‖a‖ ≤ ‖b‖
def UpperUnipotentSubgroup (x : LF) (m : ℕ) : Subgroup (x.G m) := Subgroup.closure {u | u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1}
instance (x : LF) (m : ℕ) : MeasurableSpace (x.G m ⧸ UpperUnipotentSubgroup x m) := borel _
variable {x : LF} {m n : ℕ}
def IsInvariantRadonMeasure (μ : Measure (x.G m ⧸ UpperUnipotentSubgroup x m)) : Prop :=
  μ ≠ 0 ∧ IsFiniteMeasureOnCompacts μ ∧ SMulInvariantMeasure (x.G m) _ μ
def Invariant : Prop := ∀ (x : LF) (m : ℕ), (∃ μ : Measure (x.G m ⧸ UpperUnipotentSubgroup x m), IsInvariantRadonMeasure μ) ∧
  ∀ (μ : Measure (x.G m ⧸ UpperUnipotentSubgroup x m)) (D : Ms x), IsInvariantRadonMeasure μ → ∃ c : ℝ, 0 < c ∧ ∀ F : x.G m ⧸ UpperUnipotentSubgroup x m → ℂ,
    Continuous F → Integrable F μ → iwasawaIntegral₂ D (fun g : x.G m => F ↑g⁻¹) = c * ∫ y, F y ∂μ
def IntegrableForLargeRe (μ : Measure (x.G m ⧸ UpperUnipotentSubgroup x m)) (f : ℂ → x.G m → ℂ) : Prop := ∃ c : ℝ, ∀ s : ℂ, c < s.re →
  ∃ F : x.G m ⧸ UpperUnipotentSubgroup x m → ℂ, Continuous F ∧ Integrable F μ ∧ ∀ g : x.G m, F ↑g⁻¹ = f s g
def Converge : Prop := ∀ (x : LF) (D : Ms x) (ψ : AddChar x.K Circle), Continuous ψ → ψ ≠ 1 →
  (∀ n m j (σ : Irr x n) (τ : Irr x m) (μ : Measure (x.G m ⧸ UpperUnipotentSubgroup x m)), IsInvariantRadonMeasure μ → m + j < n →
    ∀ W ∈ σ.Wh ψ, ∀ W' ∈ τ.Wh ψ⁻¹,
      (∀ h : x.G m, Integrable (fun u : Fin j × Fin m → x.K => ev W (blk n h u)) (Measure.pi fun _ => D.dx)) ∧
      IntegrableForLargeRe μ fun s h => (∫ u : Fin j × Fin m → x.K, ev W (blk n h u) ∂Measure.pi fun _ => D.dx) * W' h *
        (‖h.val.det‖ : ℂ) ^ (s - ((n : ℂ) - m) / 2)) ∧
  ∀ n (σ τ : Irr x (n + 1)) (μ : Measure (x.G (n + 1) ⧸ UpperUnipotentSubgroup x (n + 1))), IsInvariantRadonMeasure μ →
    ∀ W ∈ σ.Wh ψ, ∀ W' ∈ τ.Wh ψ⁻¹, ∀ φ : (Fin (n + 1) → x.K) → ℂ, IsLocallyConstant φ → HasCompactSupport φ →
      IntegrableForLargeRe μ fun s g => W g * W' g * φ (g.val (Fin.last n)) * (‖g.val.det‖ : ℂ) ^ s
def DualWhittakerAndFourierClosed : Prop := ∀ x : LF, (∀ n (σ : Irr x n), ∃ σ' : Irr x n, σ.IsDual σ' ∧ ∀ ψ : AddChar x.K Circle,
    Continuous ψ → ψ ≠ 1 → ∀ W ∈ σ.Wh ψ, tilde W ∈ σ'.Wh ψ⁻¹ ∧ ∀ m < n, partialLongWeylTranslate m (tilde W) ∈ σ'.Wh ψ⁻¹) ∧
  ∀ (D : Ms x) n (φ : (Fin n → x.K) → ℂ), IsLocallyConstant φ → HasCompactSupport φ →
    IsLocallyConstant (hat D φ) ∧ HasCompactSupport (hat D φ) ∧ Integrable φ (Measure.pi fun _ => D.dx) ∧
    ∀ b, hat D (hat D φ) b = φ (-b)
def Converse : Prop := ∀ (x : LF) (D : Ms x) n (σ : Irr x n), σ.SC →
  (∀ m (τ : Irr x m), 0 < m → m < n → (τ.SC → τ.Generic) ∧ (τ.Generic → ∃ ε, HasLocalLAndEpsilonFactors D σ τ 1 1 ε)) ∧
  ∀ σ' : Irr x n, 2 ≤ n → σ'.SC → (∀ m (τ : Irr x m), 0 < m → m < n → τ.SC → ∃ ε, HasLocalLAndEpsilonFactors D σ τ 1 1 ε ∧ HasLocalLAndEpsilonFactors D σ' τ 1 1 ε) → σ.Iso σ'
def Checks : Prop := Fields ∧ Invariant ∧ Converge ∧ DualWhittakerAndFourierClosed ∧ Converse
end LocalCorrespondence
end
