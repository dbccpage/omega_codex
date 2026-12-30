import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.FrameData
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta
open Ch ArtinAllFields.Cx

theorem framed (n s D : ℕ) (pos : n ≠ 0) : ∃ bound : ℤ → ℕ, ∀ {p q r : ℕ} [Fact p.Prime] {K A₀ A : Type} [Field K] [NumberField K]
    [CommRing A₀] [Algebra ℤ_[p] A₀] [CommRing A] [Algebra ℤ_[p] A] {X : Side p K} {S : Set (Pl K)} {f : A₀ →+* A} {κ₀ : X.KroneckerData A₀} {κ : X.KroneckerData A}
    {δ : Fin (n + 1) → (Af K)ˣ →* Aˣ} {χ u σ ψ} {τ : Fin (r + 1) → Chr q K} {𝓘 : Types} (b : Bool) {ΨE : OrdinaryCoefficientSystem n K A A} {ΨY : OrdinaryCoefficientSystem (n + 1) K A A}
    (hE : IsDifferentialGraded A ΨE.Ch) (hY : IsDifferentialGraded A ΨY.Ch), S.ncard ≤ s → deg K ≤ D → IsNilpotent (p : A₀) → IsKroneckerKernelImage f κ₀ κ → IsBasis S u σ τ ψ → IsStage X S δ χ u τ →
    IsProper n 𝓘 → ΨE = X.ord S (δ ·.castSucc) (X.allow S 𝓘) A → ΨY = X.ord S δ (X.allow S (step n 𝓘 {b})) A →
    ∃ c : A₀ˣ, Framed κ S n χ (params S (δ (.last n)) u) ψ b (f c) bound (.ofSys κ hE) (.ofSys κ hY) := by
  refine ⟨fun i => i.natAbs + FrameConstruction.frameBound n s D + D * n + 2 * (D + s) + 1, ?_⟩
  intro p q r _ K A₀ A _ _ _ _ _ _ X S f κ₀ κ δ χ u σ ψ τ 𝓘 b ΨE ΨY hE hY hs hD nil k ba st pr eE eY
  have : NeZero q := by obtain ⟨e, rfl⟩ := ba.pow; infer_instance
  obtain ⟨P, F, -⟩ := FrameConstruction.exists_stage κ pos hs hD ba st pr b hE hY eE eY
  obtain ⟨c, bd⟩ := FrameConstruction.exists_bdry (φ := P.φ₁.comp f) (κ := κ₀) (κ' := P.κ₁) (fun _ _ _ _ => by rw [P.k₁, k]; rfl) nil S n (false == b)
  refine ⟨c, F.framed (c := f c) (fun i => ?_) bd⟩
  have := Nat.mul_le_mul_right n hD
  have : r = deg K + S.ncard - 1 := ba.card
  omega

end ArtinAllFields.Zeta
