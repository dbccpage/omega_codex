import Gln.AbcConjecture.NumberFields.Torelli.Defs

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real

def FibreLaws : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] (F : Fam W B) (Λ : AddSubgroup W), Principal Λ → ∀ b ∈ F.D,
    Principal (F.lat Λ b) ∧ Function.Bijective (F.z b) ∧ Function.Bijective (F.M b) ∧ ContinuousAt F.U b ∧
    ∃ Q : W →L[ℂ] W →L[ℂ] ℂ, (∀ x, F.ℓ x (F.z b x) + π * (‖F.U b x‖ ^ 2 : ℝ) / 2 = Q (F.z b x) (F.z b x)) ∧
      ∀ n χ ϑ, F.IsSec Λ n χ ϑ → ∃ χ' s, Sec (F.lat Λ b) n χ' s ∧ Hol n s ∧ ∀ x, s (F.U b x) = F.flat n ϑ b x

def LatticeLaws : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W), Principal Λ → (∀ R, ((Λ : Set W) ∩ ball 0 R).Finite) ∧ (∃ R, ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ R) ∧
    (∀ T, Symp T → Principal (img T Λ)) ∧
    ∀ K : Submodule ℂ W, Splits Λ K → Principal (Λ.comap K.subtype.toAddMonoidHom)

end AbcNumberFields.Torelli
