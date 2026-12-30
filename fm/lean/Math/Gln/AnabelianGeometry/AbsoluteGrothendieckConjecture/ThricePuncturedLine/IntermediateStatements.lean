import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.Statement

namespace AbsoluteGrothendieck.ThricePuncturedLine
open NumberField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Gam Geo)
open AbsoluteGrothendieck.L0 (Qb IsLine1)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ Fre IsMarkedExtension₂ chi InL Can CanI IsEmbeddingOverBase Out EmbeddingDecompositionGroup)
noncomputable section

def PlacesConjugateOfRestrictEq : Prop := ∀ (K : IntermediateField ℚ (Kb ℚ)) (O O' : ValuationSubring (Kb ℚ)),
    (∀ z ∈ K, z ∈ O ↔ z ∈ O') → ∃ σ : AbsGaloisGroup₂ ℚ, (∀ z ∈ K, σ z = z) ∧ ∀ z : Kb ℚ, z ∈ O ↔ σ z ∈ O'
def Res_Cut : Prop := ∀ (K : IntermediateField ℚ (Kb ℚ)) (O : ValuationSubring (Kb ℚ))
    (ψ : IsLocalRing.ResidueField O ≃+* IsLocalRing.ResidueField O),
    (∀ z : O, (z : Kb ℚ) ∈ K → ψ (IsLocalRing.residue O z) = IsLocalRing.residue O z) →
    ∃ σ ∈ Dec O, (∀ z ∈ K, σ z = z) ∧
      ∀ z w : O, (w : Kb ℚ) = σ z → IsLocalRing.residue O w = ψ (IsLocalRing.residue O z)

variable (l : ℕ) [Fact l.Prime]

def Stab_Cut : Prop := ∀ ι : Kb ℚ →+* Qb l,
    ∃ O : ValuationSubring (Kb ℚ), (l : Kb ℚ) ∈ O.nonunits ∧ ∀ σ ∈ Dec O, ∃ τ : padicAbsGaloisGroup l,
      (∀ z : Kb ℚ, ι (σ z) = τ (ι z)) ∧ padicCyclotomicChar τ = chi l ℚ σ
def Tame_Cut : Prop := ∀ (q : ℕ) (O : ValuationSubring (Kb ℚ)), q.Prime → q ≠ l → (q : Kb ℚ) ∈ O.nonunits →
    (∀ τ ∈ Inr O, chi l ℚ τ = 1) ∧ ∃ φ : AbsGaloisGroup₂ ℚ, (chi l ℚ φ : ℤ_[l]) = q ∧ (∀ τ ∈ Inr O, φ * τ * φ⁻¹ ∈ Inr O) ∧
      ∀ c : AbsGaloisGroup₂ ℚ → ℤ_[l], IsHom l (Inr O) c → ∀ τ ∈ Inr O, c (φ * τ * φ⁻¹) = q * c τ

def IsLocalThreePointLineQuotient {F : Type} [Group F] [TopologicalSpace F] (ρ : (⊤ : Subgroup (padicAbsGaloisGroup l)) →* MulAut F) (x : Fin 3 → F)
    (ζ : ℕ+ → Qb l) (h : ℤ_[l]ˣ) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℚ_[l] Ω) (_ : Algebra (RatFunc ℚ_[l]) Ω)
    (_ : IsScalarTower ℚ_[l] (RatFunc ℚ_[l]) Ω) (_ : IsAlgClosure (RatFunc ℚ_[l]) Ω) (j : Qb l →ₐ[ℚ_[l]] Ω)
    (π : Geo ℚ_[l] Ω →* F), Continuous π ∧ Function.Surjective π ∧
    (∀ γ : Geo ℚ_[l] Ω, Out ℚ_[l] (![0, 1] : Fin 2 → ℚ_[l]) (γ : Ω ≃ₐ[RatFunc ℚ_[l]] Ω) → π γ = 1) ∧
    (∀ σ : (⊤ : Subgroup (padicAbsGaloisGroup l)), ∃ T : Ω ≃ₐ[RatFunc ℚ_[l]] Ω,
      (∀ s : Qb l, T (j s) = j ((σ : padicAbsGaloisGroup l) s)) ∧ ∀ γ γ' : Geo ℚ_[l] Ω,
        (γ' : Ω ≃ₐ[RatFunc ℚ_[l]] Ω) = T * γ * T⁻¹ → π γ' = ρ σ (π γ)) ∧
    (∀ c : Fin 2, ∃ (ν : Geo ℚ_[l] Ω) (f y : F), Can ℚ_[l] (fun M : ℕ+ => j (ζ M))
      (algebraMap ℚ_[l] Ω ((![0, 1] : Fin 2 → ℚ_[l]) c)) (ν : Ω ≃ₐ[RatFunc ℚ_[l]] Ω) ∧
      IsPadicPower₂ l (x c.castSucc) (h : ℤ_[l]) y ∧ π ν = f * y * f⁻¹) ∧
    ∃ (ν : Geo ℚ_[l] Ω) (f y : F), CanI ℚ_[l] (fun M : ℕ+ => j (ζ M)) (ν : Ω ≃ₐ[RatFunc ℚ_[l]] Ω) ∧
      IsPadicPower₂ l (x 2) (h : ℤ_[l]) y ∧ π ν = f * y * f⁻¹
def LocalRestrictionTheorem : Prop := l ≠ 2 → ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ ℚ) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker) (ι : Kb ℚ →+* Qb l),
    ProP l pr.ker → MarkSys l α β x → IsMarkedExtension₂ l (chi l ℚ) pr x → G1E l pr ι →
    ∃ ρ : (⊤ : Subgroup (padicAbsGaloisGroup l)) →* MulAut pr.ker, IsLine1 l ρ x ∧
      ∀ σ : (⊤ : Subgroup (padicAbsGaloisGroup l)), ∃ e : E, (e, (σ : padicAbsGaloisGroup l)) ∈ Gam pr l ι ∧ ρ σ = MulAut.conjNormal e
def MobiusThreePointNormalization : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : (⊤ : Subgroup (padicAbsGaloisGroup l)) →* MulAut F) (x : Fin 3 → F) (ζ : ℕ+ → Qb l),
    IsLine1 l ρ x → (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) → (∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) →
    ∃ h : ℤ_[l]ˣ, IsLocalThreePointLineQuotient l ρ x ζ h

end
end AbsoluteGrothendieck.ThricePuncturedLine
