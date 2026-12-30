import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.BaseChange

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
variable {k k' : Type} [Field k] [Field k'] {n : ℕ} (l : ℕ) (X : Cu k n) (X' : Cu k' n)
abbrev Cu.DeJ (j : ℕ) : Type := X.TowerGroup₂ l ⧸ FrattiniFrame.frattiniSeries₂ (X.TowerGroup₂ l) l j
def MtJ (j : ℕ) (φ : X.A ≃+* X.A) (φ' : X'.A ≃+* X'.A) : Prop :=
  ∃ (ψ : X.T l ≃+* X.T l) (ψ' : X'.T l ≃+* X'.T l) (al : X.DeJ l j ≃* X'.DeJ l j), IsTowerLift₂ l X φ ψ ∧ IsTowerLift₂ l X' φ' ψ' ∧
    (∀ i, ∃ W : towerPlace k X.L X.A l (Set.range X.S), twOverSet k X.L {X.S i} _ W.1 ∧
      ∃ W' : towerPlace k' X'.L X'.A l (Set.range X'.S), twOverSet k' X'.L {X'.S i} _ W'.1 ∧
        ((twStab W).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (X.TowerGroup₂ l) l j))).map al.toMonoidHom =
          (twStab W').map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (X'.TowerGroup₂ l) l j))) ∧
    ∀ σ σ' τ τ', twIsConj ψ σ σ' → twIsConj ψ' τ τ' → al (QuotientGroup.mk σ) = QuotientGroup.mk τ →
      al (QuotientGroup.mk σ') = QuotientGroup.mk τ'
def E1j : Prop := H2 fun _ l _ n _ _ _ _ X X' _ _ φ φ' => ∀ (j : ℕ) (τ : TestDatum l n), τ.b = 0 → τ.r = 0 →
  Nat.card τ.Γ ≤ j → MtJ l X X' j φ φ' → cnt X τ 1 φ = cnt X' τ 1 φ'

def E2P : Prop := H2 fun p l _ _ k k' _ _ X X' z z' φ φ' => PadicSections.V.IsAlgebraicOverFiniteField k' → ∀ d, 1 ≤ d → (∀ a (c : k), c ^ l ^ a = 1 → z c = c ^ p ^ d) →
  (∀ a (c : k'), c ^ l ^ a = 1 → z' c = c ^ p ^ d) → Eqv l X X' φ φ' → ∃ M, 1 ≤ M ∧ OuterActionsMatch l X X' (φ ^ M) (φ' ^ M)
def BaseChangeCounts : Prop := H2 fun _ l _ _ k k' _ _ X X' z z' φ φ' => ∀ (s : k →+* k') (θ : X.L →+* X'.L), IsLabelledHomOver X X' s θ →
  IntermediateField.adjoin k' (Set.range θ) = ⊤ → (∀ x y : X.L, φ (algebraMap _ _ x) = algebraMap _ _ y →
    φ' (algebraMap _ _ (θ x)) = algebraMap _ _ (θ y)) → Eqv l X X' φ φ'
def E6t : Prop := H2 fun _ l _ _ k k' _ _ X X' z z' φ φ' => ∀ (s : k ≃+* k') (θ : X.L ≃+* X'.L), IsLabelledHomOver X X' s.toRingHom θ.toRingHom →
  (∀ x y : X.L, φ (algebraMap _ _ x) = algebraMap _ _ y → φ' (algebraMap _ _ (θ x)) = algebraMap _ _ (θ y)) → Eqv l X X' φ φ'

end
end LabelledCurveModuli
end G
end PadicSections
