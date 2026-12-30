import Mathlib
namespace AbsoluteGrothendieck.VirtualCharacterLemmas
noncomputable section

def IsOpenKernelCharacter {H : Type} [Group H] [TopologicalSpace H] (θ : H → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) ℂ), IsLocallyConstant ρ ∧ ∀ g, θ g = (ρ g).trace
def VCh {H : Type} [Group H] [TopologicalSpace H] (θ : H → ℂ) : Prop :=
  ∃ θ1 θ2, IsOpenKernelCharacter θ1 ∧ IsOpenKernelCharacter θ2 ∧ θ = θ1 - θ2
variable (l : ℕ) [Fact l.Prime]
def ex (x : ZMod l) : ℂ := ZMod.stdAddChar x
def Pro (P : Type) [Group P] [TopologicalSpace P] : Prop :=
  ∀ N : Subgroup P, N.Normal → IsOpen (N : Set P) → ∃ k, N.index = l ^ k
def IsLocallyConstantHomToAdd {P A : Type} [Group P] [TopologicalSpace P] [AddCommGroup A] (κ : P → A) : Prop :=
  IsLocallyConstant κ ∧ ∀ g h, κ (g * h) = κ g + κ h

def ProfiniteExponentialSumCharacter : Prop := l ≠ 2 → ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (n : ℕ) (θ : P → ℂ), Pro l P → n ^ 4 < l → VCh θ →
    (∀ g, ∃ x : Fin n → ZMod l, ∀ j : ℕ, θ (g ^ j) = ∑ i, ex l (j * x i)) →
    ∃ lam : Fin n → P → ZMod l, (∀ i, IsLocallyConstantHomToAdd (lam i)) ∧ ∀ g, θ g = ∑ i, ex l (lam i g)
def ProfiniteHomFamilyLemma : Prop := l ≠ 2 → ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (G A : Type) [Group G] [Fintype G] [AddCommGroup A] [Module (ZMod l) A]
    [Finite A] [DistribMulAction G A] (c : P → A), Pro l P → Fintype.card G ^ 4 < l →
    (Fintype.card G).factorial ^ 2 < l → 2 * Fintype.card G ^ 2 < l →
    IsLocallyConstant (fun g => MulAction.orbit G (c g)) →
    (∀ g (j : ℕ), c (g ^ j) ∈ MulAction.orbit G (j • c g)) →
    (∀ b : A →+ ZMod l, VCh fun g => ∑ γ : G, ex l (b (γ • c g))) →
    ∃ κ : P → A, IsLocallyConstantHomToAdd κ ∧ (∀ g, κ g ∈ MulAction.orbit G (c g)) ∧
      ∀ κ', IsLocallyConstantHomToAdd κ' → (∀ g, κ' g ∈ MulAction.orbit G (c g)) → ∃ γ : G, ∀ g, κ' g = γ • κ g
def ProfiniteTransferLemma : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H] (P : Subgroup H) (G A A0 : Type) [Group G] [Fintype G]
    [AddCommGroup A] [Module (ZMod l) A] [Finite A] [DistribMulAction G A] [AddCommGroup A0]
    [Module (ZMod l) A0] [Finite A0] [DistribMulAction G A0] (φ : A →+ A0) (c : H → A) (κ : P → A)
    (κ0 : H → A0), 2 * Fintype.card G < l → IsClosed (P : Set H) → Pro l P →
    (∀ N : Subgroup H, N.Normal → IsOpen (N : Set H) → ¬ l ∣ (P ⊔ N).index) →
    (∀ (γ : G) a, φ (γ • a) = γ • φ a) → IsLocallyConstant (fun g => MulAction.orbit G (c g)) →
    (∀ g h, c (g * h * g⁻¹) ∈ MulAction.orbit G (c h)) →
    (∀ g (j : ℕ), c (g ^ j) ∈ MulAction.orbit G (j • c g)) → IsLocallyConstantHomToAdd κ →
    (∀ x : P, κ x ∈ MulAction.orbit G (c x)) → IsLocallyConstantHomToAdd κ0 → (∀ x : P, κ0 x = φ (κ x)) →
    (∀ γ : G, (∀ x : P, γ • κ0 x = κ0 x) → ∀ x : P, γ • κ x = κ x) →
    ∃ κ' : H → A, IsLocallyConstantHomToAdd κ' ∧ (∀ x : P, κ' x = κ x) ∧ ∀ h, κ' h ∈ MulAction.orbit G (c h)
def ProfiniteOddPrimeCharacterStatement : Prop := l ≠ 2 → ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (n : ℕ) (m : ℤ) (a b : P → ZMod l) (θ : P → ℂ), Pro l P →
    n ^ 2 < l → IsLocallyConstantHomToAdd a → IsLocallyConstantHomToAdd b → Function.Surjective (fun g => (a g, b g)) →
    (∀ u : P → ZMod l, IsLocallyConstantHomToAdd u → ∃ U : P → ZMod (l ^ 2), IsLocallyConstantHomToAdd U ∧ ∀ g, ZMod.cast (U g) = u g) → VCh θ →
    (∃ N : Subgroup P, N.Normal ∧ IsOpen (N : Set P) ∧ (∀ g, ∀ x ∈ N, θ (g * x) = θ g) ∧
      ∑ᶠ q : P ⧸ N, ‖θ q.out‖ ^ 2 ≤ (n : ℝ) ^ 2 * N.index) →
    (∀ g, a g ≠ 0 ∨ b g ≠ 0 → θ g = 0) → θ 1 = l * m → ¬ (l : ℤ) ∣ m →
    (∀ g (j : ℕ), θ (g ^ (1 + l * j)) = θ g) →
    ∃ T : P → ZMod l, IsLocallyConstant T ∧ ∀ g h, T (g * h) = T g + T h + a g * b h
end
end AbsoluteGrothendieck.VirtualCharacterLemmas
