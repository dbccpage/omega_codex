import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LevelStatements


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
section
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {τ : Type} {i : ℕ}
def Tw2 (m m' : PointNilpotentModule K τ i) (θ : Matrix m'.κ m.κ K) (ν : ℕ) (η : ℝ) : Prop := ∃ (U : Submodule K (m.κ → K)) (U' : Submodule K (m'.κ → K)),
  (1 - η) * card m.κ + Module.finrank K U' ≤ Module.finrank K U ∧
    ∀ P : MvPolynomial τ ℤ, (∀ v, P.degreeOf v ≤ ν) → ∀ u ∈ U, θ *ᵥ m.φ P *ᵥ u - m'.φ P *ᵥ θ *ᵥ u ∈ U'
def Cv2 (z : (τ → ℤ) → W.M.F) (ν i : ℕ) (ε R : ℝ) : Prop := ∀ (m m' : PointNilpotentModule K τ i) (θ : Matrix m'.κ m.κ K) (η : ℝ), Bij θ → Tw2 m m' θ ν η →
  dist (op θ (ds fun x => z (m.w x))) (ds fun x => z (m'.w x)) ≤ ε + R * √η
theorem IntertwinesOffShare.two {m m' : PointNilpotentModule K τ i} {θ ν η} (h : IntertwinesOffShare m m' θ ν η) : Tw2 m m' θ ν η :=
  let ⟨U, a, c⟩ := h; ⟨U, ⊥, by simpa using a, fun P d u k => sub_eq_zero.2 (c P d u k)⟩
end
def JetModuloSmallSubspaceStatement : Prop := ∀ w c : ℕ, ∃ C : ℕ, AtP w C fun p _ _ _ 𝒥 t a b => ∀ (τ : Type) [Fintype τ] (𝓜 : Finset (τ → ℕ)) (D j ν i : ℕ)
  (G : NameSampleSpace → 𝓜 → ZMod (p ^ w)), card τ ≤ t → IsLowerSet (𝓜 : Set (τ → ℕ)) → (∀ m ∈ 𝓜, ∀ v, m v ≤ D) → j ≤ w → D * b * t ^ C ≤ ν → ν < p →
  i * t ^ C ≤ a → JetTheory.Unif G → ∀ r > 0, Cv2 (zj 𝒥 a b j G) ν i (t⁻¹ ^ c + C * (card τ + 1) ^ (j - 1) * t / r) r
theorem JetModuloSmallSubspaceStatement.cv (h : JetModuloSmallSubspaceStatement) : JetWindowStatement := fun w c => (h w c).imp fun _ h p _ _ W 𝒥 t a b h₁ h₂ h₃ h₄ τ _ 𝓜 D j ν i G k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ r k m m' θ η u v =>
  h p W 𝒥 t a b h₁ h₂ h₃ h₄ τ 𝓜 D j ν i G k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ r k m m' θ η u v.two

end JetModuleSystems.U
