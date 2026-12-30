import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Statement

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def groupAlgebraAugmentation (G : Type) [Group G] : MonoidAlgebra (ZMod p) G →ₐ[ZMod p] ZMod p :=
  MonoidAlgebra.lift _ _ _ 1

section
variable {Φ : Type} [Group Φ]

def quotientOutFun (U : Subgroup Φ) (f : Φ → ZMod p) : Φ ⧸ U → ZMod p :=
  fun t => f (Quotient.out t)

def coeffWeightedSum (U : Subgroup Φ) [U.Normal] (e : Φ ⧸ U → ZMod p) (u : QuotientGroupAlgebra p U) : ZMod p :=
  u.coeff.sum fun h a => a * e h
end

def universalCrossedHomsExist : Prop :=
  ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ]
    [TotallyDisconnectedSpace Φ] (d : ℕ) (x : Fin d → (⊤ : Subgroup Φ)) (U : Subgroup Φ)
    [U.Normal], ProP p Φ → FreeSys p ⊤ d x → IsOpen (U : Set Φ) →
    ∃ dd : Fin d → Φ → QuotientGroupAlgebra p U, (∀ j, Crossed p U (dd j)) ∧
      (∀ i j, dd j (x i) = if i = j then 1 else 0) ∧
      ∀ c, Crossed p U c → ∀ g, c g = ∑ j, dd j g * c (x j)

def universalCrossedHomAugmentation : Prop :=
  ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ]
    [TotallyDisconnectedSpace Φ] (d : ℕ) (x : Fin d → (⊤ : Subgroup Φ)) (U : Subgroup Φ)
    [U.Normal] (ε₁ : Fin d → Φ → ZMod p) (ε₂ : Fin d → Fin d → Φ → ZMod p)
    (dd : Fin d → Φ → QuotientGroupAlgebra p U),
    ProP p Φ → FreeSys p ⊤ d x → IsOpen (U : Set Φ) → IsDualCharacterFamily p d x ε₁ → IsUnitriangularCoordFamily p d x ε₁ ε₂ →
    (∀ l, ∀ u ∈ U, ε₁ l u = 0) → (∀ j, Crossed p U (dd j)) →
    (∀ i j, dd j (x i) = if i = j then 1 else 0) →
    ∀ i g, aug p U (dd i g) = ε₁ i g ∧
      ∀ l, coeffWeightedSum p U (quotientOutFun p U (ε₁ l)) (dd i g) = ε₂ l i g

def pGroupAlgebraFacts : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
    (∀ (n : ℕ) (Ψ : Matrix (Fin n) (Fin n) (MonoidAlgebra (ZMod p) G)),
      IsUnit (Ψ.map (groupAlgebraAugmentation p G)).det →
        Function.Injective fun v : Fin n → MonoidAlgebra (ZMod p) G => v ᵥ* Ψ) ∧
    (∀ u : MonoidAlgebra (ZMod p) G, groupAlgebraAugmentation p G u ≠ 0 → IsUnit u) ∧
    ∀ u : MonoidAlgebra (ZMod p) G, groupAlgebraAugmentation p G u = 0 →
      u ∈ Submodule.span (ZMod p)
        (Set.range fun g : G => MonoidAlgebra.single g (1 : ZMod p) - 1)

def levelMatrixInvertible : Prop :=
  universalCrossedHomsExist p → universalCrossedHomAugmentation p → pGroupAlgebraFacts p →
  ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ]
    [TotallyDisconnectedSpace Φ] (d : ℕ) (x : Fin d → (⊤ : Subgroup Φ)) (R : Subgroup Φ)
    (β₀ : Φ → ZMod p) (ε₁ : Fin d → Φ → ZMod p) (ε₂ : Fin d → Fin d → Φ → ZMod p)
    (U : Subgroup Φ) [U.Normal],
    ProP p Φ → FreeSys p ⊤ d x → R.Normal → IsClosed (R : Set Φ) →
    IsDualCharacterFamily p d x ε₁ → (∀ i, ∀ r ∈ R, ε₁ i r = 0) → IsUnitriangularCoordFamily p d x ε₁ ε₂ →
    IsOpen (U : Set Φ) → R ≤ U → (∀ l, ∀ u ∈ U, ε₁ l u = 0) → HasPoincareDualityClassAtLevel p R β₀ U →
    ∀ r ∈ R, β₀ r ≠ 0 →
      IsUnit (Matrix.of fun i j => ε₂ i j r).det ∧
        ∀ r' ∈ R, ∃ y : QuotientGroupAlgebra p U, ∀ c, Crossed p U c → c r' = y * c r

def nakayamaInvariantCharacterExists : Prop :=
  ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ]
    [TotallyDisconnectedSpace Φ] (R₀ R : Subgroup Φ),
    ProP p Φ → R₀.Normal → R.Normal → IsClosed (R₀ : Set Φ) → IsClosed (R : Set Φ) → R₀ < R →
    ∃ U₁ : Subgroup Φ, U₁.Normal ∧ IsOpen (U₁ : Set Φ) ∧ R ≤ U₁ ∧
      ∃ η : Φ → ZMod p, IsLocallyConstant η ∧ (∀ a ∈ U₁, ∀ b ∈ U₁, η (a * b) = η a + η b) ∧
        (∀ g, ∀ y ∈ U₁, η (g * y * g⁻¹) = η y) ∧ (∀ y ∈ R₀, η y = 0) ∧ ∃ y ∈ R, η y ≠ 0

def crossedHomNormLift : Prop :=
  ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ]
    [TotallyDisconnectedSpace Φ] (U₁ U : Subgroup Φ) [U.Normal] (η : Φ → ZMod p),
    ProP p Φ → U₁.Normal → IsOpen (U₁ : Set Φ) → IsOpen (U : Set Φ) → U ≤ U₁ →
    IsLocallyConstant η → (∀ a ∈ U₁, ∀ b ∈ U₁, η (a * b) = η a + η b) →
    (∀ g, ∀ y ∈ U₁, η (g * y * g⁻¹) = η y) →
    ∃ c, Crossed p U c ∧ ∀ y ∈ U, ∀ t : Φ ⧸ U, (c y).coeff t = η y

theorem aug_eq_groupAlgebraAugmentation {Φ : Type} [Group Φ] (U : Subgroup Φ) [U.Normal] :
    aug p U = groupAlgebraAugmentation p (Φ ⧸ U) := rfl

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
