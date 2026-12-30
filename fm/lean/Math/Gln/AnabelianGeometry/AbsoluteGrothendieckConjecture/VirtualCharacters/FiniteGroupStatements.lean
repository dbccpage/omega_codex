import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.CharacterDefs

namespace AbsoluteGrothendieck.VirtualCharacterLemmas
noncomputable section
variable (l : ℕ) [Fact l.Prime]

def PGroupSubgroupOfSmallIndexEqTop : Prop := ∀ (G : Type) [Group G] [Fintype G] (K : Subgroup G), IsPGroup l G →
    Fintype.card G < l * Nat.card K → K = ⊤
def PGroupNotCoveredByFew : Prop := ∀ (G : Type) [Group G] [Fintype G] (ι : Type) (s : Finset ι)
    (K : ι → Subgroup G), IsPGroup l G → s.card < l → (∀ g, ∃ i ∈ s, g ∈ K i) → ∃ i ∈ s, K i = ⊤
def ExponentialSumsDeterminePermutation : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → ZMod l) (y : κ → ZMod l),
    (∀ j : ℕ, ∑ i, ex l (j * x i) = ∑ i, ex l (j * y i)) → ∃ σ : ι ≃ κ, ∀ i, x i = y (σ i)

def AbelianExponentialSumCharacter : Prop := ∀ (G : Type) [Group G] [Fintype G] (n : ℕ) (θ : G → ℂ), IsPGroup l G →
    (∀ g h : G, g * h = h * g) → n ^ 4 < l → IsVirtualCharacter θ →
    (∀ g, ∃ x : Fin n → ZMod l, ∀ j : ℕ, θ (g ^ j) = ∑ i, ex l (j * x i)) →
    ∃ lam : Fin n → G → ZMod l, (∀ i, IsHomToAddGroup (lam i)) ∧ ∀ g, θ g = ∑ i, ex l (lam i g)
def FiniteExponentialSumCharacter : Prop := ∀ (G : Type) [Group G] [Fintype G] (n : ℕ) (θ : G → ℂ), IsPGroup l G →
    n ^ 4 < l → IsVirtualCharacter θ →
    (∀ g, ∃ x : Fin n → ZMod l, ∀ j : ℕ, θ (g ^ j) = ∑ i, ex l (j * x i)) →
    ∃ lam : Fin n → G → ZMod l, (∀ i, IsHomToAddGroup (lam i)) ∧ ∀ g, θ g = ∑ i, ex l (lam i g)
def HomFamilyLinearProjections : Prop := ∀ (Q : Type) [Group Q] [Fintype Q] (ι A : Type) [Fintype ι]
    [AddCommGroup A] [Module (ZMod l) A] [Finite A] (O : Q → ι → A), IsPGroup l Q →
    (Fintype.card ι).factorial ^ 2 < l → 2 * Fintype.card ι ^ 2 < l →
    (∀ b : A →+ ZMod l, ∃ μ : ι → Q → ZMod l, (∀ i, IsHomToAddGroup (μ i)) ∧
      ∀ g, ∃ σ : Equiv.Perm ι, ∀ i, b (O g i) = μ (σ i) g) →
    ∃ κ : ι → Q → A, (∀ i, IsHomToAddGroup (κ i)) ∧ ∀ g, ∃ σ : Equiv.Perm ι, ∀ i, O g i = κ (σ i) g
def FiniteTransferLemma : Prop := ∀ (H : Type) [Group H] [Fintype H] (P : Subgroup H) (G A A0 : Type)
    [Group G] [Fintype G] [AddCommGroup A] [Module (ZMod l) A] [DistribMulAction G A]
    [AddCommGroup A0] [Module (ZMod l) A0] [DistribMulAction G A0] (φ : A →+ A0) (c : H → A)
    (κ : P → A) (κ0 : H → A0), Fintype.card G < l → IsPGroup l P → ¬ l ∣ P.index →
    (∀ (γ : G) a, φ (γ • a) = γ • φ a) →
    (∀ g h, c (g * h * g⁻¹) ∈ MulAction.orbit G (c h)) →
    (∀ g (j : ℕ), c (g ^ j) ∈ MulAction.orbit G (j • c g)) → IsHomToAddGroup κ →
    (∀ x : P, κ x ∈ MulAction.orbit G (c x)) → IsHomToAddGroup κ0 → (∀ x : P, κ0 x = φ (κ x)) →
    (∀ γ : G, (∀ x : P, γ • κ0 x = κ0 x) → ∀ x : P, γ • κ x = κ x) →
    ∃ κ' : H → A, IsHomToAddGroup κ' ∧ (∀ x : P, κ' x = κ x) ∧ ∀ h, κ' h ∈ MulAction.orbit G (c h)
def ConstituentOfPrimeDegree : Prop := ∀ (G : Type) [Group G] [Fintype G] (n : ℕ) (m : ℤ) (a b : G → ZMod l)
    (θ : G → ℂ), IsPGroup l G → n ^ 2 < l → IsHomToAddGroup a → IsHomToAddGroup b →
    Function.Surjective (fun g => (a g, b g)) → IsVirtualCharacter θ →
    ∑ g, ‖θ g‖ ^ 2 ≤ (n : ℝ) ^ 2 * Fintype.card G →
    (∀ g, a g ≠ 0 ∨ b g ≠ 0 → θ g = 0) → θ 1 = l * m → ¬ (l : ℤ) ∣ m →
    ∃ ρ : G →* Matrix (Fin l) (Fin l) ℂ, Irred ρ ∧ (∀ g, a g ≠ 0 ∨ b g ≠ 0 → (ρ g).trace = 0) ∧
      ∃ k : ℤ, k ≠ 0 ∧ ip θ (fun g => (ρ g).trace) = k
def PrimeDegreeConstituentScalar : Prop := ∀ (G : Type) [Group G] [Fintype G] (n : ℕ) (k : ℤ) (a b : G → ZMod l)
    (θ : G → ℂ) (ρ : G →* Matrix (Fin l) (Fin l) ℂ), IsPGroup l G → n ^ 2 < l → IsHomToAddGroup a → IsHomToAddGroup b →
    Function.Surjective (fun g => (a g, b g)) →
    ∑ g, ‖θ g‖ ^ 2 ≤ (n : ℝ) ^ 2 * Fintype.card G →
    (∀ g (j : ℕ), θ (g ^ (1 + l * j)) = θ g) → Irred ρ →
    (∀ g, a g ≠ 0 ∨ b g ≠ 0 → (ρ g).trace = 0) → k ≠ 0 → ip θ (fun g => (ρ g).trace) = k →
    ∀ x, a x = 0 → b x = 0 → ∃ t : ZMod l, ρ x = ex l t • (1 : Matrix (Fin l) (Fin l) ℂ)
def PlaneProjectiveCocycle : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] (d : ℕ)
    (ρ : P →* Matrix (Fin d) (Fin d) ℂ) (a b : P → ZMod l) (A B : P → ZMod (l ^ 2)),
    IsLocallyConstant ρ → IsLocallyConstantHomToAdd a → IsLocallyConstantHomToAdd b → IsLocallyConstantHomToAdd A → IsLocallyConstantHomToAdd B → (∀ g, ZMod.cast (A g) = a g) →
    (∀ g, ZMod.cast (B g) = b g) → Function.Surjective (fun g => (a g, b g)) →
    (∀ x, a x = 0 → b x = 0 → ∃ t : ZMod l, ρ x = ex l t • (1 : Matrix (Fin d) (Fin d) ℂ)) →
    ¬ (∀ g h, ρ g * ρ h = ρ h * ρ g) →
    ∃ T : P → ZMod l, IsLocallyConstant T ∧ ∀ g h, T (g * h) = T g + T h + a g * b h

end
end AbsoluteGrothendieck.VirtualCharacterLemmas
