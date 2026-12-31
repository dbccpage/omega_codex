import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section PD
variable {Φ : Type} [Group Φ]

abbrev QuotientGroupAlgebra (U : Subgroup Φ) [U.Normal] := MonoidAlgebra (ZMod p) (Φ ⧸ U)

def bar (U : Subgroup Φ) [U.Normal] (g : Φ) : QuotientGroupAlgebra p U := MonoidAlgebra.single (g : Φ ⧸ U) 1

def aug (U : Subgroup Φ) [U.Normal] : QuotientGroupAlgebra p U →ₐ[ZMod p] ZMod p := MonoidAlgebra.lift _ _ _ 1

variable [TopologicalSpace Φ]

def Crossed (U : Subgroup Φ) [U.Normal] (c : Φ → QuotientGroupAlgebra p U) : Prop :=
  IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + bar p U g * c h

def HasPoincareDualityClassAtLevel (R : Subgroup Φ) (β₀ : Φ → ZMod p) (U : Subgroup Φ) [U.Normal] : Prop :=
  ∃ β : Φ → QuotientGroupAlgebra p U, (∀ r ∈ R, ∀ r' ∈ R, β (r * r') = β r + β r') ∧
    (∀ g, ∀ r ∈ R, β (g * r * g⁻¹) = bar p U g * β r) ∧ (∀ r ∈ R, aug p U (β r) = β₀ r) ∧
    ∀ g, ∃ c, Crossed p U c ∧ ∀ r ∈ R, c r = β r * (bar p U g - 1)

def IsDualCharacterFamily (d : ℕ) (x : Fin d → (⊤ : Subgroup Φ)) (ε₁ : Fin d → Φ → ZMod p) : Prop :=
  ∀ i, IsLocallyConstant (ε₁ i) ∧ (∀ g h, ε₁ i (g * h) = ε₁ i g + ε₁ i h) ∧
    ∀ j, ε₁ i (x j) = if i = j then 1 else 0

def IsUnitriangularCoordFamily (d : ℕ) (x : Fin d → (⊤ : Subgroup Φ)) (ε₁ : Fin d → Φ → ZMod p)
    (ε₂ : Fin d → Fin d → Φ → ZMod p) : Prop :=
  ∀ i j, IsLocallyConstant (ε₂ i j) ∧
    (∀ g h, ε₂ i j (g * h) = ε₂ i j g + ε₁ i g * ε₁ j h + ε₂ i j h) ∧ ∀ l, ε₂ i j (x l) = 0
end PD

def FiniteLevelPoincareDuality : Prop :=
  ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ]
    [TotallyDisconnectedSpace Φ] (d : ℕ) (x : Fin d → (⊤ : Subgroup Φ)) (R : Subgroup Φ)
    (β₀ : Φ → ZMod p) (ε₁ : Fin d → Φ → ZMod p) (ε₂ : Fin d → Fin d → Φ → ZMod p),
    ProP p Φ → FreeSys p ⊤ d x → R.Normal → IsClosed (R : Set Φ) →
    IsDualCharacterFamily p d x ε₁ → (∀ i, ∀ r ∈ R, ε₁ i r = 0) → IsUnitriangularCoordFamily p d x ε₁ ε₂ →
    (∀ (U : Subgroup Φ) [U.Normal], IsOpen (U : Set Φ) → R ≤ U → HasPoincareDualityClassAtLevel p R β₀ U) →
    ∀ r ∈ R, β₀ r ≠ 0 →
      (Subgroup.normalClosure {r}).topologicalClosure = R ∧
        IsUnit (Matrix.of fun i j => ε₂ i j r).det

def FreeSystemCharactersExist : Prop :=
  ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ]
    [TotallyDisconnectedSpace Φ] (d : ℕ) (x : Fin d → (⊤ : Subgroup Φ)),
    ProP p Φ → FreeSys p ⊤ d x →
      ∃ (ε₁ : Fin d → Φ → ZMod p) (ε₂ : Fin d → Fin d → Φ → ZMod p),
        IsDualCharacterFamily p d x ε₁ ∧ IsUnitriangularCoordFamily p d x ε₁ ε₂

def CommutatorPoincareDualityInstance : Prop :=
  ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ]
    [TotallyDisconnectedSpace Φ] (x : Fin 2 → (⊤ : Subgroup Φ)),
    ProP p Φ → FreeSys p ⊤ 2 x →
      ∃ β₀ : Φ → ZMod p,
        β₀ ((x 0 : Φ) * x 1 * (x 0 : Φ)⁻¹ * (x 1 : Φ)⁻¹) ≠ 0 ∧
        ∀ (U : Subgroup Φ) [U.Normal], IsOpen (U : Set Φ) →
          (Subgroup.normalClosure {(x 0 : Φ) * x 1 * (x 0 : Φ)⁻¹ * (x 1 : Φ)⁻¹}).topologicalClosure
            ≤ U →
          HasPoincareDualityClassAtLevel p (Subgroup.normalClosure
            {(x 0 : Φ) * x 1 * (x 0 : Φ)⁻¹ * (x 1 : Φ)⁻¹}).topologicalClosure β₀ U

def CrossedLiftCharacterVanishing : Prop :=
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] (χ : H → ZMod p),
    (∀ k : ℕ, IsOpen {g : H | ∀ t : H →* Multiplicative (ZMod (p ^ k)), IsLocallyConstant t →
      t g = 1}) →
    (∀ (U : Subgroup H) [U.Normal], IsOpen (U : Set H) →
      ∃ c, Crossed p U c ∧ ∀ g, aug p U (c g) = χ g) →
    ∀ (g : H) (k : ℕ), (∀ (j : ℕ) (t : H →* Multiplicative (ZMod (p ^ j))), IsLocallyConstant t →
      t (g ^ p ^ k) = 1) → χ g = 0

section KOS
abbrev KoszulGroupRing (t k : ℕ) := AddMonoidAlgebra 𝓞_ℂ_[p] (Fin t → ZMod (p ^ k))

def KoszulGenerator (t k : ℕ) (i : Fin t) : KoszulGroupRing p t k := AddMonoidAlgebra.single (Pi.single i 1) 1 - 1

def KoszulNormElement (t k : ℕ) (i : Fin t) : KoszulGroupRing p t k :=
  ∑ j : ZMod (p ^ k), AddMonoidAlgebra.single (Pi.single i j) 1

def KoszulAugmentation (t k : ℕ) : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] 𝓞_ℂ_[p] := AddMonoidAlgebra.lift _ _ _ 1
end KOS

def KoszulDivisibility : Prop :=
  ∀ (t k σ : ℕ) (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (γ : 𝓞_ℂ_[p]) (g : KoszulGroupRing p t k),
    γ ≠ 0 → σ < t →
    (∀ j, ∑ i, KoszulGenerator p t k i * C i j = γ • g * KoszulGenerator p t k j) →
    (∀ ψ : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] ℂ_[p], (C.map ψ).rank ≤ σ) →
      ((p : 𝓞_ℂ_[p]) ^ (k * t)) ∣ γ ^ σ * KoszulAugmentation p t k g ^ (σ + 1) * (p : 𝓞_ℂ_[p]) ^ (k * σ)

def KoszulNormProductInstance : Prop :=
  ∀ t k : ℕ, 0 < t →
    (∀ j, ∑ i, KoszulGenerator p t k i * (0 : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) i j =
      (1 : 𝓞_ℂ_[p]) • (∏ i, KoszulNormElement p t k i) * KoszulGenerator p t k j) ∧
    (∀ ψ : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] ℂ_[p],
      ((0 : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)).map ψ).rank ≤ 0) ∧
    KoszulAugmentation p t k (∏ i, KoszulNormElement p t k i) = (p : 𝓞_ℂ_[p]) ^ (k * t)

def KoszulDivisibilityFailsAtZeroScalar : Prop :=
  ∀ t k : ℕ, 0 < t → 0 < k →
    (∀ j, ∑ i, KoszulGenerator p t k i * (0 : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) i j =
      (0 : 𝓞_ℂ_[p]) • (1 : KoszulGroupRing p t k) * KoszulGenerator p t k j) ∧
    (∀ ψ : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] ℂ_[p],
      ((0 : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)).map ψ).rank ≤ 0) ∧
    ¬ ((p : 𝓞_ℂ_[p]) ^ (k * t)) ∣
      (0 : 𝓞_ℂ_[p]) ^ 0 * KoszulAugmentation p t k 1 ^ (0 + 1) * (p : 𝓞_ℂ_[p]) ^ (k * 0)

def NormMapsLatticeIntoPrimeMultiple : Prop :=
  ∀ (n k : ℕ) (x : Module.End ℤ_[p] (Fin n → ℤ_[p]))
    (ω : LinearMap.BilinForm ℤ_[p] (Fin n → ℤ_[p])) (δ : ℤ_[p])
    (ω' : LinearMap.BilinForm ℤ_[p] (LinearMap.ker (x - 1))),
    x ^ p = 1 → n = 2 + p * k → Module.finrank ℤ_[p] (LinearMap.ker (x - 1)) = 2 + k →
    Function.Bijective ω → (∀ a b, ω (x a) (x b) = ω a b) → (∀ a, ω a a = 0) →
    Function.Bijective ω' →
    (∀ a b : LinearMap.ker (x - 1), ω (a : Fin n → ℤ_[p]) (b : Fin n → ℤ_[p]) = δ * ω' a b) →
    ∀ a, ∃ b, (∑ i ∈ Finset.range p, x ^ i) a = (p : ℤ_[p]) • b

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
