import Gln.AbcConjecture.NumberFields.Torelli.Theta.LatticesAndFibres

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real

def ThetasExist : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] (F : Fam W B) (Λ : AddSubgroup W), Principal Λ →
    Nonempty (F.Thetas Λ)

def Universal : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W],
  ∃ (m : ℕ) (F : Fam W (Fin m → ℂ)) (β : (W →L[ℝ] W) → Fin m → ℂ) (u : (W →L[ℝ] W) → W →L[ℂ] W),
    ContinuousOn β {T | Symp T} ∧ ContinuousOn u {T | Symp T} ∧
      ∀ T, Symp T → β T ∈ F.D ∧ (∀ x, ‖u T x‖ = ‖x‖) ∧ ∀ x, T x = u T (F.U (β T) x)

end AbcNumberFields.Torelli
